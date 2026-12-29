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

contract MyTokenM1SelfTransfer {
    uint256 public totalSupply;
    address public minter;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    constructor(uint256 initialSupply) {
        minter = msg.sender;
        _mint(msg.sender, initialSupply);
    }

    function transfer(address to, uint256 value) public returns (bool ok) {
        _transfer(msg.sender, to, value);
        return true;
    }

    function approve(address spender, uint256 value) public returns (bool ok) {
        require(spender != address(0), "zero address");
        allowance[msg.sender][spender] = value;
        return true;
    }

    function transferFrom(address from, address to, uint256 value) public returns (bool ok) {
        uint256 allowed = allowance[from][msg.sender];
        require(allowed >= value, "insufficient allowance");
        allowance[from][msg.sender] = allowed - value;
        _transfer(from, to, value);
        return true;
    }

    function mint(address to, uint256 value) public {
        require(msg.sender == minter, "not minter");
        _mint(to, value);
    }

    function _transfer(address from, address to, uint256 value) internal {
        require(to != address(0), "zero address");
        uint256 fromBalance = balanceOf[from];
        uint256 toBalance = balanceOf[to];
        require(fromBalance >= value, "insufficient balance");
        balanceOf[from] = fromBalance - value;
        balanceOf[to] = toBalance + value;
    }

    function _mint(address to, uint256 value) internal {
        require(to != address(0), "zero address");
        totalSupply += value;
        balanceOf[to] += value;
    }
}

/// Contraexemplo encontrado pelo Boitatá (semente 1, sequência 65): invariante quebrado: soma de balanceOf = totalSupply.
contract MyTokenSelfTransferCounterexample {
    BoitataVm private constant vm = BoitataVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address private constant token = address(uint160(0xc0000000));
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
        // MyTokenM1SelfTransfer(100)
        _deploy(ator1, token, bytes.concat(type(MyTokenM1SelfTransfer).creationCode, hex"0000000000000000000000000000000000000000000000000000000000000064"), 0);
    }

    function test_counterexample() public {
        bool ok;
        bytes memory ret;
        BoitataVm.Log[] memory logs;
        // 1. ator1 → MyTokenM1SelfTransfer(token).transfer(ator1, 1)  ⇒ ok (true)
        vm.recordLogs();
        vm.prank(ator1);
        (ok, ret) = token.call(abi.encodeCall(MyTokenM1SelfTransfer.transfer, (ator1, 1)));
        _check(1, ok, ret, true, hex"0000000000000000000000000000000000000000000000000000000000000001");
        logs = vm.getRecordedLogs();
        _logCount(1, logs, 0);
        (ok, ret) = address(this).call(abi.encodeCall(this.boitataCheck, ()));
        require(ok && abi.decode(ret, (bool)), "boitata: invariante quebrado: soma de balanceOf = totalSupply");
    }

    /// A propriedade violada no fim do contraexemplo (um revert também a viola).
    function boitataCheck() external returns (bool) {
        return MyTokenM1SelfTransfer(token).balanceOf(address(uint160(0x10000))) == MyTokenM1SelfTransfer(token).totalSupply();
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
