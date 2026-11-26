// SPDX-License-Identifier: UNLICENSED
// solc: error Explicit type conversion not allowed from "uint160" to "address payable"
// minisol: reject type
// payable(x) só aceita address (ou o literal 0).
pragma solidity ^0.8.0;

contract C { function f(uint160 x) public pure returns (address payable) { return payable(x); } }
