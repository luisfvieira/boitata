// SPDX-License-Identifier: Apache-2.0
// solc: error Undeclared identifier
// minisol: reject type
// Função external chamada internamente.
pragma solidity ^0.8.0;

contract C { function g() external {} function f() public { g(); } }
