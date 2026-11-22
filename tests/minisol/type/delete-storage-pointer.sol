// SPDX-License-Identifier: UNLICENSED
// solc: error cannot be applied to type struct C.S storage pointer
// minisol: reject type
// delete em ponteiro de storage local.
pragma solidity ^0.8.0;

contract C { struct S { uint a; } S s; function f() public { S storage p = s; delete p; } }
