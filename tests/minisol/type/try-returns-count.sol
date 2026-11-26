// SPDX-License-Identifier: UNLICENSED
// solc: error Function returns 1 values, but returns clause has 2 variables.
// minisol: reject type
// returns de try com mais variáveis que os retornos da função.
pragma solidity ^0.8.0;

interface I { function f() external returns (uint); }
contract C { function g(I i) public { try i.f() returns (uint a, uint b) {} catch {} } }
