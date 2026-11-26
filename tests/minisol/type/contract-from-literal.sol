// SPDX-License-Identifier: UNLICENSED
// solc: error Explicit type conversion not allowed
// minisol: reject type
// Conversão de literal para tipo de contrato.
pragma solidity ^0.8.0;

interface I { function f() external; }
contract C { function g() public pure returns (I) { return I(0); } }
