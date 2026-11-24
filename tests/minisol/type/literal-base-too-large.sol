// SPDX-License-Identifier: UNLICENSED
// solc: error Literal too large
// minisol: reject type
// Literal deslocado por um não literal precisa caber em uint256 (a base).
pragma solidity ^0.8.0;

contract C { function f(uint n) public pure returns (uint) { return (2**300) << n; } }
