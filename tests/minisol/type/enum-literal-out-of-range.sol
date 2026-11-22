// SPDX-License-Identifier: UNLICENSED
// solc: error Explicit type conversion not allowed from "int_const 5" to "enum C.E"
// minisol: reject type
// Literal fora do intervalo do enum.
pragma solidity ^0.8.0;

contract C { enum E { A, B } function f() public pure returns (E) { return E(5); } }
