// SPDX-License-Identifier: Apache-2.0
// solc: error cannot be applied to types int8 and uint8
// minisol: reject type
// Sem tipo comum entre inteiros com e sem sinal.
pragma solidity ^0.8.0;

contract C { function f(int8 a, uint8 b) public pure returns (int16) { return a + b; } }
