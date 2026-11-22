// SPDX-License-Identifier: UNLICENSED
// solc: error Explicit type conversion not allowed from "enum C.E" to "int256"
// minisol: reject type
// Enum não converte para inteiro com sinal (diverge da documentação).
pragma solidity ^0.8.0;

contract C { enum E { A, B } function f(E e) public pure returns (int256) { return int256(e); } }
