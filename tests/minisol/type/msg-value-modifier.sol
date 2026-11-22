// SPDX-License-Identifier: UNLICENSED
// solc: error This modifier uses "msg.value"
// minisol: reject type
// Modificador que usa msg.value aplicado a função pública não payable.
pragma solidity ^0.8.0;

contract C { modifier m() { require(msg.value > 0); _; } function f() public m {} }
