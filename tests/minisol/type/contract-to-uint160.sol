// SPDX-License-Identifier: UNLICENSED
// solc: error Explicit type conversion not allowed from "contract I" to "uint160".
// minisol: reject type
// Conversão de tipo de contrato para uint160.
pragma solidity ^0.8.0;

interface I { function f() external; }
contract C { function g(I a) public pure returns (uint160) { return uint160(a); } }
