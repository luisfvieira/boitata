// SPDX-License-Identifier: Apache-2.0
// solc: error Invalid array length, expected integer literal or constant expression
// minisol: reject type
// Condicional no tamanho de um array.
pragma solidity ^0.8.27;

contract C { uint8[true ? 2 : 3] a; }
