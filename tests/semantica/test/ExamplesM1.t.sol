// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";
import {MyTokenM1} from "examples/MyTokenM1.sol";
import {AdoptionM1} from "examples/AdoptionM1.sol";
import {MyTokenM1SelfTransfer} from "examples/MyTokenM1SelfTransfer.sol";
import {MyTokenM1Unchecked} from "examples/MyTokenM1Unchecked.sol";

/// Confirma no EVM os resultados que os testes Haskell da F4 esperam do interpretador extraído
/// (hs/solpbt-core/test/Main.hs) para os exemplos do fragmento M1. Cada teste aqui tem um
/// correspondente lá, com os mesmos atores e valores. Os testes `test_m1Bug*` reexecutam os
/// contraexemplos que o motor PBT da F8 (hs/solpbt-pbt/test/Main.hs) encontra nas variantes
/// com bugs plantados e confirmam que eles quebram o invariante também no EVM.
contract ExamplesM1Test is Base {
    address internal constant ALICE = address(uint160(0xA11CE));
    address internal constant BOB = address(uint160(0xB0B));
    address internal constant CAROL = address(uint160(0xCA201));

    function deployToken() internal returns (MyTokenM1 t) {
        vm.prank(ALICE);
        t = new MyTokenM1(100);
    }

    function test_m1Deploy() public {
        MyTokenM1 t = deployToken();
        require(t.totalSupply() == 100 && t.balanceOf(ALICE) == 100 && t.minter() == ALICE, "deploy");
    }

    function test_m1Transfer() public {
        MyTokenM1 t = deployToken();
        vm.prank(ALICE);
        require(t.transfer(BOB, 30), "returns true");
        require(t.balanceOf(ALICE) == 70 && t.balanceOf(BOB) == 30 && t.totalSupply() == 100, "after");
    }

    function test_m1TransferReverts() public {
        MyTokenM1 t = deployToken();
        vm.prank(ALICE);
        expectRevert(address(t), abi.encodeCall(t.transfer, (BOB, 101)), errorData("insufficient balance"));
        vm.prank(ALICE);
        expectRevert(address(t), abi.encodeCall(t.transfer, (address(0), 1)), errorData("zero address"));
        require(t.balanceOf(ALICE) == 100 && t.balanceOf(BOB) == 0, "state unchanged");
    }

    function test_m1ApproveTransferFrom() public {
        MyTokenM1 t = deployToken();
        vm.prank(ALICE);
        require(t.approve(BOB, 50), "approve");
        require(t.allowance(ALICE, BOB) == 50, "allowance 50");
        vm.prank(BOB);
        require(t.transferFrom(ALICE, CAROL, 20), "transferFrom");
        require(t.balanceOf(CAROL) == 20 && t.allowance(ALICE, BOB) == 30, "after transferFrom");
        vm.prank(BOB);
        expectRevert(address(t), abi.encodeCall(t.transferFrom, (ALICE, BOB, 31)),
            errorData("insufficient allowance"));
    }

    function test_m1Mint() public {
        MyTokenM1 t = deployToken();
        vm.prank(BOB);
        expectRevert(address(t), abi.encodeCall(t.mint, (BOB, 1)), errorData("not minter"));
        vm.prank(ALICE);
        expectPanic(address(t), abi.encodeCall(t.mint, (BOB, type(uint256).max)), 0x11);
        require(t.totalSupply() == 100 && t.balanceOf(BOB) == 0, "state unchanged");
    }

    /// Função internal não está no despacho; sem fallback, reverte sem dados.
    function test_m1InternalNotCallable() public {
        MyTokenM1 t = deployToken();
        vm.prank(ALICE);
        expectRevert(address(t), abi.encodeWithSignature("_mint(address,uint256)", ALICE, 1), "");
    }

    /// Argumento que não decodifica para o tipo do parâmetro (address com bits altos sujos):
    /// revert sem dados, como o `args_ok` da semântica.
    function test_m1BadArgument() public {
        MyTokenM1 t = deployToken();
        bytes memory data = abi.encodeWithSelector(t.transfer.selector, uint256(1) << 160, uint256(1));
        vm.prank(ALICE);
        expectRevert(address(t), data, "");
    }

    function test_m1Adoption() public {
        AdoptionM1 d = new AdoptionM1();
        vm.prank(ALICE);
        require(d.adopt(3) == 3, "returns 3");
        require(d.adopters(3) == ALICE && d.adopters(4) == address(0), "adopters");
        vm.prank(BOB);
        expectRevert(address(d), abi.encodeCall(d.adopt, (16)), errorData("invalid pet"));
        require(d.adopters(3) == ALICE, "state unchanged");
    }

    /// Contraexemplo do motor PBT para MyTokenM1SelfTransfer: alice transfere 1 token para si
    /// mesma e cria um token; a soma dos saldos passa de totalSupply.
    function test_m1BugSelfTransfer() public {
        vm.prank(ALICE);
        MyTokenM1SelfTransfer t = new MyTokenM1SelfTransfer(100);
        vm.prank(ALICE);
        require(t.transfer(ALICE, 1), "returns true");
        require(t.balanceOf(ALICE) == 101 && t.totalSupply() == 100, "supply invariant broken");
    }

    /// Contraexemplo do motor PBT para MyTokenM1Unchecked: alice transfere 101 tokens tendo 100;
    /// o saldo dela dá a volta para type(uint256).max.
    function test_m1BugUnchecked() public {
        vm.prank(ALICE);
        MyTokenM1Unchecked t = new MyTokenM1Unchecked(100);
        vm.prank(ALICE);
        require(t.transfer(BOB, 101), "returns true");
        require(t.balanceOf(ALICE) == type(uint256).max && t.balanceOf(BOB) == 101, "wrapped");
        require(t.totalSupply() == 100, "supply unchanged");
    }
}
