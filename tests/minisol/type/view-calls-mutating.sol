// SPDX-License-Identifier: Apache-2.0
// solc: error Function cannot be declared as view because this expression (potentially) modifies the state
// minisol: reject type
// view chamando função interna não view.
pragma solidity ^0.8.0;

contract C { uint x; function g() internal { x = 1; } function f() public view { g(); } }
