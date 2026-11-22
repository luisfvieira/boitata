// SPDX-License-Identifier: UNLICENSED
// solc: error is only valid in storage because it contains a (nested) mapping
// minisol: reject type
// Struct com mapeamento em memory.
pragma solidity ^0.8.0;

contract C { struct S { mapping(uint=>uint) m; uint a; } function f() public { S memory s; } }
