// SPDX-License-Identifier: Apache-2.0
// solc: error The placeholder statement "_" cannot be used inside an "unchecked" block
// minisol: reject type
// Placeholder dentro de unchecked.
pragma solidity ^0.8.0;

contract C { modifier m() { unchecked { _; } } function f() public m {} }
