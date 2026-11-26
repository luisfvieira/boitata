// SPDX-License-Identifier: UNLICENSED
// solc: error Function declared as pure, but this expression (potentially) reads from the environment or state
// minisol: reject type
// Ler um saldo é view.
pragma solidity ^0.8.0;

contract C { function f(address a) public pure returns (uint) { return a.balance; } }
