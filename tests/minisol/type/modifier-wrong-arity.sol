// SPDX-License-Identifier: UNLICENSED
// solc: error Wrong argument count for modifier invocation
// minisol: reject type
// Aplicação de modificador com o número errado de argumentos.
pragma solidity ^0.8.0;

contract C { modifier m(uint a) { _; } function f() public m {} }
