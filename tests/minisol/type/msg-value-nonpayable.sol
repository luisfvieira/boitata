// SPDX-License-Identifier: UNLICENSED
// solc: error "msg.value" and "callvalue()" can only be used in payable public functions
// minisol: reject type
// msg.value em função pública que não é payable.
pragma solidity ^0.8.0;

contract C { function f() public returns (uint) { return msg.value; } }
