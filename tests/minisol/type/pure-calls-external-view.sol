// SPDX-License-Identifier: Apache-2.0
// solc: error Function declared as pure, but this expression (potentially) reads from the environment or state
// minisol: reject type
// Função pure chamando uma função externa view.
pragma solidity ^0.8.0;

interface I { function f() external view returns (uint); }
contract C { function g(I i) public pure returns (uint) { return i.f(); } }
