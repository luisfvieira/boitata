// SPDX-License-Identifier: UNLICENSED
// solc: error Function declared as pure, but this expression (potentially) reads from the environment or state
// minisol: reject type
// Leitura através de ponteiro de storage em função pure.
pragma solidity ^0.8.0;

contract C { struct S { uint a; } function g(S storage p) internal pure returns (uint) { return p.a; } }
