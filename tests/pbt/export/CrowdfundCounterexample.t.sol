// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

interface BoitataVm {
    struct Log { bytes32[] topics; bytes data; address emitter; }
    function prank(address) external;
    function deal(address, uint256) external;
    function etch(address, bytes calldata) external;
    function warp(uint256) external;
    function roll(uint256) external;
    function prevrandao(bytes32) external;
    function recordLogs() external;
    function getRecordedLogs() external returns (Log[] memory);
}

contract Crowdfund {
    uint256 public constant MIN = 10;

    event Contributed(address indexed, uint256, uint256);

    error Closed(uint256, uint256);
    error TooSmall(uint256, uint256);

    address payable public immutable beneficiary;
    uint256 public immutable goal;
    uint256 public immutable deadline;
    uint256 public seed;
    uint256 public raised;
    mapping(address => uint256) public contributions;

    modifier open {
        if (block.timestamp >= deadline) {
            revert Closed(block.timestamp, deadline);
        }
        _;
    }

    constructor(address payable beneficiary_, uint256 goal_, uint256 duration) payable {
        beneficiary = beneficiary_;
        goal = goal_;
        deadline = block.timestamp + duration;
        seed = msg.value;
    }

    function contribute() external payable open returns (uint256) {
        if (msg.value < MIN) {
            return raised;
        }
        credit(msg.sender);
        return raised;
    }

    function contributeFor(address who) external payable open {
        if (msg.value < MIN) {
            revert TooSmall(msg.value, MIN);
        }
        credit(who);
    }

    function credit(address who) internal {
        contributions[who] += msg.value;
        raised += msg.value;
        emit Contributed(who, msg.value, raised);
    }

    function reached() public view returns (bool) {
        return raised >= goal;
    }

    function held() external view returns (uint256) {
        return address(this).balance;
    }

    function balanceOf(address a) external view returns (uint256) {
        return a.balance;
    }

    function isBeneficiary(address a) external view returns (bool) {
        return a == beneficiary;
    }

    function payee() external view returns (address payable) {
        return payable(msg.sender);
    }

    function status() external view returns (uint256) {
        if (reached()) {
            return 2;
        }
        return block.timestamp < deadline ? 1 : 0;
    }
}

/// Contraexemplo encontrado pelo Boitatá (semente 1, sequência 129): invariante quebrado: saldo = seed + raised.
contract CrowdfundCounterexample {
    BoitataVm private constant vm = BoitataVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address private constant fund = address(uint160(0xc0000000));
    address private constant ator1 = address(uint160(0x10000));
    address private constant ator2 = address(uint160(0x20000));
    address private constant ator3 = address(uint160(0x30000));

    error BoitataStepDiffers(uint256 step, bool ok, bytes ret);
    error BoitataLogCountDiffers(uint256 step, uint256 count);
    error BoitataLogDiffers(uint256 step, uint256 index);
    error BoitataBalanceDiffers(address account, uint256 balance);

    function setUp() public {
        vm.warp(1);
        vm.roll(1);
        vm.prevrandao(bytes32(uint256(0)));
        vm.deal(ator1, 1000000);
        vm.deal(ator2, 1000000);
        vm.deal(ator3, 1000000);
        // Crowdfund(ator3, 100000, 1000) com 7 wei
        _deploy(ator1, fund, bytes.concat(type(Crowdfund).creationCode, hex"000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000186a000000000000000000000000000000000000000000000000000000000000003e8"), 7);
    }

    function test_counterexample() public {
        bool ok;
        bytes memory ret;
        BoitataVm.Log[] memory logs;
        // 1. ator1 → Crowdfund(fund).contribute{value: 1}()  ⇒ ok (0)
        vm.recordLogs();
        vm.prank(ator1);
        (ok, ret) = fund.call{value: 1}(abi.encodeCall(Crowdfund.contribute, ()));
        _check(1, ok, ret, true, hex"0000000000000000000000000000000000000000000000000000000000000000");
        logs = vm.getRecordedLogs();
        _logCount(1, logs, 0);
        (ok, ret) = address(this).call(abi.encodeCall(this.boitataCheck, ()));
        require(ok && abi.decode(ret, (bool)), "boitata: invariante quebrado: saldo = seed + raised");
    }

    /// A propriedade violada no fim do contraexemplo (um revert também a viola).
    function boitataCheck() external returns (bool) {
        return fund.balance == Crowdfund(fund).seed() + Crowdfund(fund).raised();
    }

    function _deploy(address from, address where, bytes memory init, uint256 value) private {
        vm.etch(where, init);
        vm.prank(from);
        (bool ok, bytes memory runtime) = where.call{value: value}("");
        require(ok, "boitata: falha na implanta\u00e7\u00e3o");
        vm.etch(where, runtime);
    }

    function _check(uint256 step, bool ok, bytes memory ret, bool wantOk, bytes memory want) private pure {
        if (ok != wantOk || keccak256(ret) != keccak256(want)) revert BoitataStepDiffers(step, ok, ret);
    }

    function _logCount(uint256 step, BoitataVm.Log[] memory logs, uint256 n) private pure {
        if (logs.length != n) revert BoitataLogCountDiffers(step, logs.length);
    }

    function _log(uint256 step, uint256 k, BoitataVm.Log memory l, address emitter, bytes32[] memory topics, bytes memory data) private pure {
        if (l.emitter != emitter || keccak256(abi.encode(l.topics)) != keccak256(abi.encode(topics))
            || keccak256(l.data) != keccak256(data)) revert BoitataLogDiffers(step, k);
    }

    function _balance(address account, uint256 want) private view {
        if (account.balance != want) revert BoitataBalanceDiffers(account, account.balance);
    }

    function _topics(bytes32 t0) private pure returns (bytes32[] memory ts) {
        ts = new bytes32[](1);
        ts[0] = t0;
    }

    function _topics(bytes32 t0, bytes32 t1) private pure returns (bytes32[] memory ts) {
        ts = new bytes32[](2);
        ts[0] = t0;
        ts[1] = t1;
    }

    function _topics(bytes32 t0, bytes32 t1, bytes32 t2) private pure returns (bytes32[] memory ts) {
        ts = new bytes32[](3);
        ts[0] = t0;
        ts[1] = t1;
        ts[2] = t2;
    }

    function _topics(bytes32 t0, bytes32 t1, bytes32 t2, bytes32 t3) private pure returns (bytes32[] memory ts) {
        ts = new bytes32[](4);
        ts[0] = t0;
        ts[1] = t1;
        ts[2] = t2;
        ts[3] = t3;
    }
}
