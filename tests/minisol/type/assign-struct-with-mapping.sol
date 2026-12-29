// SPDX-License-Identifier: Apache-2.0
// solc: error Types in storage containing (nested) mappings cannot be assigned to
// minisol: reject type
// Atribuição de struct com mapeamento.
pragma solidity ^0.8.0;

contract C { struct S { mapping(uint=>uint) m; uint a; } S x; S y; function f() public { x = y; } }
