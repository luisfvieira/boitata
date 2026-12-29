// SPDX-License-Identifier: Apache-2.0
// solc: error storage pointer type and can be accessed without prior assignment
// minisol: reject type
// Ponteiro de storage lido antes de atribuído.
pragma solidity ^0.8.0;

contract C { struct S { uint a; } function f() public view { S storage s; s.a; } }
