// SPDX-License-Identifier: Apache-2.0
// solc: error Function cannot be declared as view because this expression (potentially) modifies the state.
// minisol: reject type
// Chamada de baixo nível numa função view.
pragma solidity ^0.8.0;

contract C { function f(address a) public view returns (bool ok) { (ok, ) = a.call(""); } }
