// SPDX-License-Identifier: Apache-2.0
// solc: error Unary negation is only allowed for signed integers
// minisol: reject type
// Menos unário em inteiro sem sinal.
pragma solidity ^0.8.0;

contract C { function f(uint a) public pure returns (uint) { return -a; } }
