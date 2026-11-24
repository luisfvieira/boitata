// SPDX-License-Identifier: UNLICENSED
// solc: error Exponent too large
// minisol: reject type
// Expoente literal sem tipo móvel (maior que 2^256 - 1).
pragma solidity ^0.8.0;

contract C { function f(uint x) public pure returns (uint) { return x ** (2**300); } }
