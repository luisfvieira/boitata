// SPDX-License-Identifier: Apache-2.0
// solc: error Invalid array length, expected integer literal or constant expression
// minisol: reject type
// Variável de estado no tamanho de um array.
pragma solidity ^0.8.27;

contract C { uint256 n = 2; uint8[n] a; }
