// SPDX-License-Identifier: Apache-2.0
// solc: error Explicit type conversion not allowed from "uint16" to "bytes4"
// minisol: reject type
// uint e bytes de larguras diferentes.
pragma solidity ^0.8.0;

contract C { function f(uint16 a) public pure returns (bytes4) { return bytes4(a); } }
