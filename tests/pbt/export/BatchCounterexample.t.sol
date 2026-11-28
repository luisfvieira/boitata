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

contract Batch {
    struct Payment {
        address to;
        uint64 amount;
    }

    mapping(address => uint64) public balanceOf;
    uint64 public paid;

    function payBatch(Payment[] memory ps) public {
        uint256 i = 0;
        while (i < ps.length) {
            balanceOf[ps[i].to] += ps[i].amount;
            i += 1;
        }
        if (ps.length > 0) {
            paid += ps[0].amount;
        }
    }
}

/// Contraexemplo encontrado pelo solpbt (semente 1, sequência 3): invariante quebrado: soma de balanceOf = paid.
contract BatchCounterexample {
    SolpbtVm private constant vm = SolpbtVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address private constant batch = address(uint160(0xc0000000));
    address private constant ator1 = address(uint160(0x10000));
    address private constant ator2 = address(uint160(0x20000));
    address private constant ator3 = address(uint160(0x30000));

    error SolpbtStepDiffers(uint256 step, bool ok, bytes ret);

    function setUp() public {
        vm.warp(1);
        vm.roll(1);
        vm.prevrandao(bytes32(uint256(0)));
        // Batch()
        _deploy(ator1, batch, type(Batch).creationCode, 0);
    }

    function test_counterexample() public {
        bool ok;
        bytes memory ret;
        // 1. ator1 → Batch(batch).payBatch([Payment(ator1, 0), Payment(ator1, 1)])  ⇒ ok
        vm.prank(ator1);
        (ok, ret) = batch.call(bytes.concat(Batch.payBatch.selector, hex"000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000001"));
        _check(1, ok, ret, true, "");
        (ok, ret) = address(this).call(abi.encodeCall(this.solpbtCheck, ()));
        require(ok && abi.decode(ret, (bool)), "solpbt: invariante quebrado: soma de balanceOf = paid");
    }

    /// A propriedade violada no fim do contraexemplo (um revert também a viola).
    function solpbtCheck() external returns (bool) {
        return uint256(Batch(batch).balanceOf(address(uint160(0x10000)))) == Batch(batch).paid();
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
