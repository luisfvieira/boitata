// SPDX-License-Identifier: UNLICENSED
// solc: error Built-in binary operator < cannot be applied to types int_const -1 and int_const 300
// minisol: reject type
// Comparação entre literais usa o tipo comum dos tipos móveis (int8 e uint16 não têm).
pragma solidity ^0.8.0;

contract C { function f() public pure returns (bool) { return -1 < 300; } }
