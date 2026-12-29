// SPDX-License-Identifier: Apache-2.0
// solc: error Undeclared identifier
// minisol: reject type
// Placeholder fora de um modificador.
pragma solidity ^0.8.0;

contract C { function f() public { _; } }
