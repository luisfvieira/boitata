// SPDX-License-Identifier: UNLICENSED
// solc: error Explicit type conversion not allowed from "int16" to "bytes2"
// minisol: reject type
// int e bytes, mesmo com a mesma largura.
pragma solidity ^0.8.0;

contract C { function f(int16 a) public pure returns (bytes2) { return bytes2(a); } }
