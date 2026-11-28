// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import "../TokenSupply.sol";

interface SolpbtVm {
    function prank(address) external;
    function deal(address, uint256) external;
    function etch(address, bytes calldata) external;
    function warp(uint256) external;
    function roll(uint256) external;
    function prevrandao(bytes32) external;
}

/// Contraexemplo encontrado pelo solpbt (semente 1, sequência 65): invariante quebrado: TokenSupplyTest.invariant_actorsWithinSupply().
contract TokenSupplyCounterexample {
    SolpbtVm private constant vm = SolpbtVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address private constant supplyTest = address(uint160(0xc0000001));
    address private constant token = address(uint160(0xc0000000));
    address private constant ator1 = address(uint160(0x10000));
    address private constant ator2 = address(uint160(0x20000));
    address private constant ator3 = address(uint160(0x30000));

    error SolpbtStepDiffers(uint256 step, bool ok, bytes ret);

    function setUp() public {
        vm.warp(1);
        vm.roll(1);
        vm.prevrandao(bytes32(uint256(0)));
        // MyTokenM1SelfTransfer(100)
        _deploy(ator1, token, bytes.concat(type(MyTokenM1SelfTransfer).creationCode, hex"0000000000000000000000000000000000000000000000000000000000000064"), 0);
        // TokenSupplyTest(token)
        _deploy(ator1, supplyTest, bytes.concat(type(TokenSupplyTest).creationCode, hex"00000000000000000000000000000000000000000000000000000000c0000000"), 0);
    }

    function test_counterexample() public {
        bool ok;
        bytes memory ret;
        // 1. ator1 → MyTokenM1SelfTransfer(token).transfer(ator1, 1)  ⇒ ok (true)
        vm.prank(ator1);
        (ok, ret) = token.call(abi.encodeCall(MyTokenM1SelfTransfer.transfer, (ator1, 1)));
        _check(1, ok, ret, true, hex"0000000000000000000000000000000000000000000000000000000000000001");
        (ok, ret) = address(this).call(abi.encodeCall(this.solpbtCheck, ()));
        require(ok && abi.decode(ret, (bool)), "solpbt: invariante quebrado: TokenSupplyTest.invariant_actorsWithinSupply()");
    }

    /// A propriedade violada no fim do contraexemplo (um revert também a viola).
    function solpbtCheck() external returns (bool) {
        vm.prank(ator1);
        return TokenSupplyTest(payable(supplyTest)).invariant_actorsWithinSupply();
    }

    function _deploy(address from, address where, bytes memory init, uint256 value) private {
        vm.etch(where, init);
        vm.prank(from);
        (bool ok, bytes memory runtime) = where.call{value: value}("");
        require(ok, "solpbt: falha na implanta\u00e7\u00e3o");
        vm.etch(where, runtime);
    }

    function _check(uint256 step, bool ok, bytes memory ret, bool wantOk, bytes memory want) private pure {
        if (ok != wantOk || keccak256(ret) != keccak256(want)) revert SolpbtStepDiffers(step, ok, ret);
    }
}
