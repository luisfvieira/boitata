// SPDX-License-Identifier: UNLICENSED
// solc: error Member "h" not found
// minisol: reject type
// Chamada externa a uma função que a interface não declara.
pragma solidity ^0.8.0;

interface I { function f() external; }
contract C { function g(I i) public { i.h(); } }
