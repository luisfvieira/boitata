// SPDX-License-Identifier: UNLICENSED
// solc: error can only be used in payable public functions
// minisol: reject type
// msg.value em função pública não payable.
pragma solidity ^0.8.0;

contract C { uint x; function f() public { x = msg.value; } }
