// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";

/// Fatos de execução de ether e payable (F3b, incremento 7). Os de chamadas externas com valor
/// estão em `Calls.t.sol` (`test_value`, `test_selfPay`).
contract EtherFacts {
    uint256 public seenValue;
    uint256 public seenBalance;
    uint256 public fromInit = msg.value;
    uint256 public ctorBalance;

    constructor() payable {
        ctorBalance = address(this).balance;
    }

    /// msg.value é o valor da transação, e o saldo do contrato já o inclui.
    function pay() external payable returns (uint256) {
        seenValue = msg.value;
        seenBalance = address(this).balance;
        return msg.value;
    }

    function nonPayable() external returns (uint256) {
        return 1;
    }

    /// Um revert devolve o valor ao remetente.
    function payThenRevert() external payable {
        seenValue = msg.value;
        revert("no");
    }

    /// Uma função interna lê o msg.value do quadro.
    function readValue() internal view returns (uint256) {
        return msg.value;
    }

    function payViaInternal() external payable returns (uint256) {
        return readValue();
    }

    function balanceOf(address a) external view returns (uint256) {
        return a.balance;
    }

    function self() external view returns (address) {
        return address(this);
    }
}

contract NonPayableCtor {
    uint256 public x;

    constructor() {
        x = 1;
    }
}

contract NoCtor {
    uint256 public x;
}

contract EtherTest is Base {
    EtherFacts internal e;
    address internal constant alice = address(0xA11CE);

    function setUp() public {
        vm.deal(address(this), 100 ether);
        e = new EtherFacts{value: 3}();
    }

    function test_payableCtorBalance() public view {
        require(address(e).balance == 3, "contract balance");
        require(e.ctorBalance() == 3, "address(this).balance in the constructor includes msg.value");
        require(e.fromInit() == 3, "initializer reads msg.value");
    }

    function test_payableValue() public {
        uint256 before = address(this).balance;
        expectReturnValue(address(e), 5, abi.encodeCall(e.pay, ()), abi.encode(uint256(5)));
        require(e.seenValue() == 5, "msg.value");
        require(e.seenBalance() == 8, "balance includes msg.value during the call");
        require(address(this).balance == before - 5, "sender debited");
        require(address(e).balance == 8, "contract credited");
    }

    function test_nonPayableRejectsValue() public {
        uint256 before = address(this).balance;
        (bool ok, bytes memory ret) = address(e).call{value: 1}(abi.encodeCall(e.nonPayable, ()));
        require(!ok && ret.length == 0, "revert without data");
        require(address(this).balance == before && address(e).balance == 3, "value not transferred");
        expectReturn(address(e), abi.encodeCall(e.nonPayable, ()), abi.encode(uint256(1)));
    }

    function test_revertRefundsValue() public {
        uint256 before = address(this).balance;
        (bool ok, bytes memory ret) = address(e).call{value: 7}(abi.encodeCall(e.payThenRevert, ()));
        require(!ok && same(ret, errorData("no")), "reverted");
        require(address(this).balance == before && address(e).balance == 3, "value refunded");
        require(e.seenValue() == 0, "write undone");
    }

    function test_internalReadsValue() public {
        expectReturnValue(address(e), 9, abi.encodeCall(e.payViaInternal, ()), abi.encode(uint256(9)));
    }

    function test_balanceOfAddress() public {
        vm.deal(alice, 42);
        require(e.balanceOf(alice) == 42, "EOA balance");
        require(e.balanceOf(address(0xDEAD)) == 0, "unknown account");
        require(e.balanceOf(address(e)) == 3, "own balance");
        require(e.self() == address(e), "address(this)");
    }

    function test_ctorValueRejected() public {
        require(deployWithValue(type(NonPayableCtor).creationCode, 1) == address(0), "non-payable constructor");
        require(deployWithValue(type(NoCtor).creationCode, 1) == address(0), "implicit constructor is non-payable");
        require(deployWithValue(type(NoCtor).creationCode, 0) != address(0), "deployed without value");
    }

    function deployWithValue(bytes memory code, uint256 value) internal returns (address a) {
        assembly {
            a := create(value, add(code, 0x20), mload(code))
        }
    }

    function expectReturnValue(address target, uint256 value, bytes memory callData, bytes memory expected)
        internal
    {
        (bool ok, bytes memory ret) = target.call{value: value}(callData);
        require(ok, "expected success");
        require(same(ret, expected), "unexpected return value");
    }

    receive() external payable {}
}
