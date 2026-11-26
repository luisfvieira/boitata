// SPDX-License-Identifier: UNLICENSED
// solc: error "msg.value" and "callvalue()" can only be used in payable public functions
// minisol: reject type
// msg.value em função external view.
pragma solidity ^0.8.0;

contract C { function f() external view returns (uint) { return msg.value; } }
