// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import "../Average.sol";

interface SolpbtVm {
    function prank(address) external;
    function deal(address, uint256) external;
    function etch(address, bytes calldata) external;
    function warp(uint256) external;
    function roll(uint256) external;
    function prevrandao(bytes32) external;
}

/// Contraexemplo encontrado pelo solpbt (semente 1, sequência 68): propriedade falsa: Average.property_averageBetween.
contract AverageCounterexample {
    SolpbtVm private constant vm = SolpbtVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address private constant avg = address(uint160(0xc0000000));
    address private constant ator1 = address(uint160(0x10000));
    address private constant ator2 = address(uint160(0x20000));
    address private constant ator3 = address(uint160(0x30000));

    error SolpbtStepDiffers(uint256 step, bool ok, bytes ret);

    function setUp() public {
        vm.warp(1);
        vm.roll(1);
        vm.prevrandao(bytes32(uint256(0)));
        // Average()
        _deploy(ator1, avg, type(Average).creationCode, 0);
    }

    function test_counterexample() public {
        bool ok;
        bytes memory ret;
        // 1. ator1 → Average(avg).property_averageBetween(1, 1)  ⇒ ok (false)
        vm.prank(ator1);
        (ok, ret) = avg.call(abi.encodeCall(Average.property_averageBetween, (1, 1)));
        _check(1, ok, ret, true, hex"0000000000000000000000000000000000000000000000000000000000000000");
        require(!ok || abi.decode(ret, (bool)), "solpbt: propriedade falsa: Average.property_averageBetween");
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
