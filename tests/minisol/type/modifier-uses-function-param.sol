// SPDX-License-Identifier: UNLICENSED
// solc: error Undeclared identifier
// minisol: reject type
// O corpo do modificador não vê os parâmetros da função.
pragma solidity ^0.8.0;

contract C { modifier m() { require(x > 0); _; } function f(uint x) public pure m {} }
