// SPDX-License-Identifier: Apache-2.0
// solc: error Return arguments required
// minisol: reject type
// return; em função com retornos nomeados.
pragma solidity ^0.8.0;

contract C { function f() public pure returns (uint r) { r = 1; return; } }
