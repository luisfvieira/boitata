// SPDX-License-Identifier: Apache-2.0
// solc: error rational_const 5 / 2
// minisol: reject type
// Expressão literal com valor não inteiro.
pragma solidity ^0.8.0;

contract C { function f() public pure returns (uint) { return 5 / 2; } }
