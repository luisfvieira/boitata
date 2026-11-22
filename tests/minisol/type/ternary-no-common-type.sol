// SPDX-License-Identifier: UNLICENSED
// solc: error does not match
// minisol: reject type
// Condicional com tipos móveis uint8 e int8.
pragma solidity ^0.8.0;

contract C { function f(bool c) public pure returns (int8) { return c ? 1 : -1; } }
