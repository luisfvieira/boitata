// SPDX-License-Identifier: UNLICENSED
// solc: error Explicit type conversion not allowed from "int8" to "uint16"
// minisol: reject type
// Conversão que muda sinal e largura de uma vez.
pragma solidity ^0.8.0;

contract C { function f(int8 a) public pure returns (uint16) { return uint16(a); } }
