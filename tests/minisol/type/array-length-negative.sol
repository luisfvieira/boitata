// SPDX-License-Identifier: Apache-2.0
// solc: error Array with negative length specified
// minisol: reject type
// Tamanho de array negativo dado por uma constante.
pragma solidity ^0.8.27;

contract C { int8 constant N = -3; uint8[N] a; }
