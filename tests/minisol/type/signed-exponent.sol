// SPDX-License-Identifier: UNLICENSED
// solc: error Exponentiation power is not allowed to be a signed integer type
// minisol: reject type
// Expoente com sinal.
pragma solidity ^0.8.0;

contract C { function f(uint a, int b) public pure returns (uint) { return a ** b; } }
