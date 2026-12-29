// SPDX-License-Identifier: Apache-2.0
// solc: error Array with fractional length specified
// minisol: reject type
// Tamanho de array fracionário (literais têm precisão arbitrária).
pragma solidity ^0.8.27;

contract C { uint8[5 / 2] a; }
