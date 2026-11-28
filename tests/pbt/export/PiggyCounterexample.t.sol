// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

interface SolpbtVm {
    function prank(address) external;
    function deal(address, uint256) external;
    function etch(address, bytes calldata) external;
    function warp(uint256) external;
    function roll(uint256) external;
    function prevrandao(bytes32) external;
}

contract Piggy {
    uint256 public total;

    receive() external payable {
        total += msg.value;
        assert(total <= 1000);
    }

    function peek() public view returns (uint256) {
        return total;
    }
}

/// Contraexemplo encontrado pelo solpbt (semente 1, sequência 22): chamada terminou em revert Panic(0x1): assert falhou.
contract PiggyCounterexample {
    SolpbtVm private constant vm = SolpbtVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address private constant piggy = address(uint160(0xc0000000));
    address private constant ator1 = address(uint160(0x10000));
    address private constant ator2 = address(uint160(0x20000));
    address private constant ator3 = address(uint160(0x30000));

    error SolpbtStepDiffers(uint256 step, bool ok, bytes ret);

    function setUp() public {
        vm.warp(1);
        vm.roll(1);
        vm.prevrandao(bytes32(uint256(0)));
        vm.deal(ator1, 1000000);
        vm.deal(ator2, 1000000);
        vm.deal(ator3, 1000000);
        // Piggy()
        _deploy(ator1, piggy, type(Piggy).creationCode, 0);
    }

    function test_counterexample() public {
        bool ok;
        bytes memory ret;
        // 1. ator1 → Piggy(piggy) envio de 1001 wei  ⇒ revert Panic(0x1): assert falhou
        vm.prank(ator1);
        (ok, ret) = piggy.call{value: 1001}("");
        _check(1, ok, ret, false, hex"4e487b710000000000000000000000000000000000000000000000000000000000000001");
        require(ok || keccak256(ret) != keccak256(abi.encodeWithSignature("Panic(uint256)", uint256(1))), "solpbt: Panic(0x1) no passo 1");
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
