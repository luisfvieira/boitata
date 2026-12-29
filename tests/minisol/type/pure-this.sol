// SPDX-License-Identifier: Apache-2.0
// solc: error Function declared as pure, but this expression (potentially) reads from the environment or state
// minisol: reject type
// address(this) em função pure.
pragma solidity ^0.8.0;

contract C { function f() public pure returns (address) { return address(this); } }
