// SPDX-License-Identifier: UNLICENSED
// solc: error Member "call" not found or not visible after argument-dependent lookup in contract I.
// minisol: reject type
// Chamada de baixo nível num tipo de contrato (exige address(i)).
pragma solidity ^0.8.0;

interface I { function f() external; }
contract C { function g(I i) public { i.call(""); } }
