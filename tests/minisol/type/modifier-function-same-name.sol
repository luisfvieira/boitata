// SPDX-License-Identifier: Apache-2.0
// solc: error Identifier already declared
// minisol: reject type
// Modificador e função com o mesmo nome.
pragma solidity ^0.8.0;

contract C { modifier m() { _; } function m() public {} }
