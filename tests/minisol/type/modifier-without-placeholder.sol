// SPDX-License-Identifier: Apache-2.0
// solc: error Modifier body does not contain '_'
// minisol: reject type
// Modificador sem placeholder.
pragma solidity ^0.8.0;

contract C { modifier m() { require(true); } function f() public m {} }
