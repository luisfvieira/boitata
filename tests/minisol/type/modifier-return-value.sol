// SPDX-License-Identifier: UNLICENSED
// solc: error Return arguments not allowed
// minisol: reject type
// return com valor em modificador.
pragma solidity ^0.8.0;

contract C { modifier m() { return 1; _; } function f() public m {} }
