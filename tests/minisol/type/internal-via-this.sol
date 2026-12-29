// SPDX-License-Identifier: Apache-2.0
// solc: error not found or not visible
// minisol: reject type
// Função internal chamada via this.
pragma solidity ^0.8.0;

contract C { function g() internal {} function f() public { this.g(); } }
