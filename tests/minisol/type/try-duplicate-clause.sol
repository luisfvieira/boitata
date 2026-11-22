// SPDX-License-Identifier: UNLICENSED
// solc: error already has a "Panic" catch clause
// minisol: reject type
// Duas cláusulas Panic.
pragma solidity ^0.8.0;

interface I { function g() external; } contract C { function f(I i) public { try i.g() { } catch Panic(uint) { } catch Panic(uint) { } } }
