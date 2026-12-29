// SPDX-License-Identifier: Apache-2.0
// solc: error cannot be applied to types bool and bool
// minisol: reject type
// bool não tem ordem.
pragma solidity ^0.8.0;

contract C { function f(bool a, bool b) public pure returns (bool) { return a < b; } }
