// SPDX-License-Identifier: Apache-2.0
// solc: error Function declared as pure, but this expression (potentially) reads
// minisol: reject type
// Modificador que lê o estado aplicado a função pure.
pragma solidity ^0.8.0;

contract C { uint s; modifier m() { require(s > 0); _; } function f() public pure m {} }
