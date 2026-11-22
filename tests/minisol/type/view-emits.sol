// SPDX-License-Identifier: UNLICENSED
// solc: error Function cannot be declared as view because this expression (potentially) modifies the state
// minisol: reject type
// Emitir evento em função view.
pragma solidity ^0.8.0;

contract C { event E(); function f() public view { emit E(); } }
