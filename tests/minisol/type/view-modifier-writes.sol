// SPDX-License-Identifier: Apache-2.0
// solc: error Function cannot be declared as view because this expression (potentially) modifies the state
// minisol: reject type
// Modificador que escreve em storage aplicado a função view.
pragma solidity ^0.8.0;

contract C { uint x; modifier m() { x = 1; _; } function f() public view m {} }
