// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.27;

import {Base, Vm} from "./Base.sol";
import {Adoption} from "examples/Adoption.sol";
import {MyToken} from "examples/MyToken.sol";
import {Bank, VulnerableBank, Attacker, IBank} from "examples/Bank.sol";

/// Confirma no EVM os resultados das derivações feitas à mão na seção "Exemplos derivados"
/// da especificação (docs/semantica/cap-exemplos.tex).
contract ExamplesTest is Base {
    address internal constant U = address(uint160(0xA11CE));
    address internal constant V = address(uint160(0xB0B));
    address internal constant M = address(uint160(0x3A11));

    // Exemplo 1: adopt(3) grava adopters[3] = U e devolve 3; adopt(16) reverte e não altera nada.
    function test_adoption() public {
        Adoption d = new Adoption();
        vm.prank(U);
        require(d.adopt(3) == 3, "returns petId");
        require(d.adopters(3) == U, "adopters[3] = U");
        vm.prank(U);
        (bool ok, bytes memory ret) = address(d).call(abi.encodeCall(d.adopt, (16)));
        require(!ok && same(ret, errorData("invalid pet")), "Error(invalid pet)");
        require(d.adopters(3) == U, "state unchanged");
    }

    // Exemplo 2: implantação, transfer(V, 30) e transfer(V, 80) que reverte com o erro customizado.
    function test_myToken() public {
        vm.recordLogs();
        vm.prank(U);
        MyToken t = new MyToken("Tok", "TK", 100);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1 && address(uint160(uint256(logs[0].topics[1]))) == address(0), "Transfer(0, U, 100)");
        require(t.totalSupply() == 100 && t.balanceOf(U) == 100 && t.minter() == U, "after deploy");

        vm.prank(U);
        require(t.transfer(V, 30), "transfer returns true");
        require(t.balanceOf(U) == 70 && t.balanceOf(V) == 30, "after transfer");

        vm.prank(U);
        (bool ok, bytes memory ret) = address(t).call(abi.encodeCall(t.transfer, (V, 80)));
        require(!ok, "second transfer reverts");
        require(same(ret, abi.encodeWithSelector(MyToken.InsufficientBalance.selector, U, 70, 80)), "custom error data");
        require(t.balanceOf(U) == 70 && t.balanceOf(V) == 30 && t.totalSupply() == 100, "state unchanged");
    }

    // Exemplo 3a: reentrância no banco vulnerável drena 6 ether com 5 reentradas.
    function test_vulnerableBank() public {
        VulnerableBank b = new VulnerableBank();
        Attacker k = new Attacker(IBank(address(b)));
        vm.deal(V, 10 ether);
        vm.deal(M, 10 ether);
        vm.prank(V);
        b.deposit{value: 5 ether}();

        vm.recordLogs();
        vm.prank(M);
        k.attack{value: 1 ether}();
        Vm.Log[] memory logs = vm.getRecordedLogs();

        require(address(b).balance == 0, "bank drained");
        require(address(k).balance == 6 ether, "attacker holds 6 ether");
        require(k.reentries() == 5, "five reentries");
        require(b.balances(V) == 5 ether && b.balances(address(k)) == 0, "records");
        require(logs.length == 7, "Deposit + 6 Withdrawal");
    }

    // Exemplo 3b: no banco correto o mesmo ataque reverte inteiro com TransferFailed().
    function test_bank() public {
        Bank b = new Bank();
        Attacker k = new Attacker(IBank(address(b)));
        vm.deal(V, 10 ether);
        vm.deal(M, 10 ether);
        vm.prank(V);
        b.deposit{value: 5 ether}();

        vm.prank(M);
        (bool ok, bytes memory ret) = address(k).call{value: 1 ether}(abi.encodeCall(k.attack, ()));
        require(!ok, "attack reverts");
        require(same(ret, abi.encodeWithSelector(Bank.TransferFailed.selector)), "TransferFailed()");
        require(address(b).balance == 5 ether && b.balances(V) == 5 ether, "bank intact");
        require(address(k).balance == 0 && k.reentries() == 0, "attacker state unchanged");
        require(M.balance == 10 ether, "attacker EOA refunded");
    }
}
