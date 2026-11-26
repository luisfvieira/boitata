// SPDX-License-Identifier: UNLICENSED
// solc: error Explicit type conversion not allowed from "uint160" to "contract I".
// minisol: reject type
// Conversão de uint160 para tipo de contrato (CE-Con só aceita endereços).
pragma solidity ^0.8.0;

interface I { function f() external; }
contract C { function g(uint160 a) public pure returns (I) { return I(a); } }
