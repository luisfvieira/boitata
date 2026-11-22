// SPDX-License-Identifier: UNLICENSED
// solc: error Explicit type conversion not allowed from "int_const 256" to "uint8"
// minisol: reject type
// Conversão explícita de literal que não cabe.
pragma solidity ^0.8.0;

contract C { function f() public pure returns (uint8) { return uint8(256); } }
