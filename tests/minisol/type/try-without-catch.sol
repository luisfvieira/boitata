// SPDX-License-Identifier: UNLICENSED
// solc: error Expected 'catch' but got '}'
// minisol: reject type
// try sem nenhuma cláusula catch.
pragma solidity ^0.8.0;

interface I { function f() external; }
contract C { function g(I i) public { try i.f() {} } }
