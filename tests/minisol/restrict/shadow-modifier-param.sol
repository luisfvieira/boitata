// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-SHADOW
// Parâmetro de modificador com o nome de uma variável de estado (o solc só avisa).
pragma solidity ^0.8.0;

contract C { uint s; modifier m(uint s) { require(s > 0); _; } function f() public m(1) {} }
