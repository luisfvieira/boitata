// SPDX-License-Identifier: UNLICENSED
// solc: error Data location must be "memory" or "calldata"
// minisol: reject type
// Parâmetro storage em função pública.
pragma solidity ^0.8.0;

contract C { struct S { uint a; } function g(S storage p) public { p.a = 1; } }
