// SPDX-License-Identifier: UNLICENSED
// solc: error cannot be applied to types uint256 and int256
// minisol: reject type
// Deslocamento por inteiro com sinal.
pragma solidity ^0.8.0;

contract C { function f(uint a, int b) public pure returns (uint) { return a << b; } }
