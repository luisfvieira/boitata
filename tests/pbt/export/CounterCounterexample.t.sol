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

contract Counter {
    uint256 public count;
    uint256 public other;

    function step() public {
        count += 1;
        assert(count < 3);
    }

    function reset() public {
        count = 0;
    }

    function noise(uint256 x) public {
        other += x;
    }
}

/// Contraexemplo encontrado pelo solpbt (semente 1, sequência 78): chamada terminou em revert Panic(0x1): assert falhou.
contract CounterCounterexample {
    SolpbtVm private constant vm = SolpbtVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address private constant counter = address(uint160(0xc0000000));
    address private constant ator1 = address(uint160(0x10000));
    address private constant ator2 = address(uint160(0x20000));
    address private constant ator3 = address(uint160(0x30000));

    error SolpbtStepDiffers(uint256 step, bool ok, bytes ret);

    function setUp() public {
        vm.warp(1);
        vm.roll(1);
        vm.prevrandao(bytes32(uint256(0)));
        // Counter()
        _deploy(ator1, counter, type(Counter).creationCode, 0);
    }

    function test_counterexample() public {
        bool ok;
        bytes memory ret;
        // 1. ator1 → Counter(counter).step()  ⇒ ok
        vm.prank(ator1);
        (ok, ret) = counter.call(abi.encodeCall(Counter.step, ()));
        _check(1, ok, ret, true, "");
        // 2. ator1 → Counter(counter).step()  ⇒ ok
        vm.prank(ator1);
        (ok, ret) = counter.call(abi.encodeCall(Counter.step, ()));
        _check(2, ok, ret, true, "");
        // 3. ator1 → Counter(counter).step()  ⇒ revert Panic(0x1): assert falhou
        vm.prank(ator1);
        (ok, ret) = counter.call(abi.encodeCall(Counter.step, ()));
        _check(3, ok, ret, false, hex"4e487b710000000000000000000000000000000000000000000000000000000000000001");
        require(ok || keccak256(ret) != keccak256(abi.encodeWithSignature("Panic(uint256)", uint256(1))), "solpbt: Panic(0x1) no passo 3");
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
