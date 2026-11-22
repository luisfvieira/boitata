// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// try/catch com returns, Error, Panic e catch genérico; try com valor; try this.f().
pragma solidity ^0.8.0;

interface IRisky {
    function run(uint256 v) external returns (uint256);
    function pay() external payable;
}

contract TryCatch {
    uint256 public lastValue;
    uint256 public lastPanic;
    string public lastReason;
    uint256 public failures;

    function attempt(IRisky r, uint256 v) public {
        try r.run(v) returns (uint256 out) {
            lastValue = out;
        } catch Error(string memory reason) {
            lastReason = reason;
        } catch Panic(uint256 code) {
            lastPanic = code;
        } catch {
            failures += 1;
        }
    }

    function attemptPay(IRisky r) public payable {
        try r.pay{value: msg.value}() {
        } catch {
            failures += 1;
        }
    }

    function selfCall(uint256 v) public returns (bool) {
        try this.mayFail(v) returns (uint256) {
            return true;
        } catch Panic(uint256) {
            return false;
        }
    }

    function mayFail(uint256 v) external pure returns (uint256) {
        return 10 / v;
    }
}
