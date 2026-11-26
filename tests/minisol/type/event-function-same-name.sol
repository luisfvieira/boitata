// SPDX-License-Identifier: UNLICENSED
// solc: error Identifier already declared
// minisol: reject type
// Evento com o nome de uma função.
pragma solidity ^0.8.0;

contract C { event f(); function f() public {} }
