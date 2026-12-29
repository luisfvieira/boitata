// SPDX-License-Identifier: Apache-2.0
// solc: error Function cannot be declared as view because this expression (potentially) modifies the state.
// minisol: reject type
// Função view chamando uma função externa que não é view nem pure (ADR 0018).
pragma solidity ^0.8.0;

interface I { function f() external returns (uint); }
contract C { function g(I i) public view returns (uint) { return i.f(); } }
