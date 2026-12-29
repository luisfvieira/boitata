// SPDX-License-Identifier: Apache-2.0
// solc: error is not implicitly convertible
// minisol: reject type
// uint8 não converte implicitamente para int16 (nem para nenhum int).
pragma solidity ^0.8.0;

contract C { function f(uint8 a) public pure returns (int16) { return a; } }
