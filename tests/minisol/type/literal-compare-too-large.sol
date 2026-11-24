// SPDX-License-Identifier: UNLICENSED
// solc: error Built-in binary operator > cannot be applied to types int_const
// minisol: reject type
// Comparação com um literal sem tipo móvel (maior que 2^256 - 1).
pragma solidity ^0.8.0;

contract C { function f() public pure returns (bool) { return 2**300 > 1; } }
