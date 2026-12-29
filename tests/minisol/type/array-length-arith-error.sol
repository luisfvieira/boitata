// SPDX-License-Identifier: Apache-2.0
// solc: error Arithmetic error when computing constant value
// minisol: reject type
// Resultado intermediário que não cabe no tipo da constante, no tamanho de um array.
pragma solidity ^0.8.27;

contract C { uint8 constant N = 200; uint8[N + N] a; }
