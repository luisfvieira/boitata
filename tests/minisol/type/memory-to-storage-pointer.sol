// SPDX-License-Identifier: Apache-2.0
// solc: error is not implicitly convertible to expected type struct C.S storage pointer
// minisol: reject type
// memory atribuída a ponteiro de storage.
pragma solidity ^0.8.0;

contract C { struct S { uint a; } S st; function f() public { S memory m; S storage s = m; s.a = 1; } }
