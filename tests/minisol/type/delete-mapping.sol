// SPDX-License-Identifier: UNLICENSED
// solc: error cannot be applied to type mapping
// minisol: reject type
// delete em mapeamento.
pragma solidity ^0.8.0;

contract C { mapping(uint=>uint) m; function f() public { delete m; } }
