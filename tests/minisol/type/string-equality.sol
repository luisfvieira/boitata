// SPDX-License-Identifier: UNLICENSED
// solc: error cannot be applied to types string memory and string memory
// minisol: reject type
// Strings não se comparam.
pragma solidity ^0.8.0;

contract C { function f(string memory a, string memory b) public pure returns (bool) { return a == b; } }
