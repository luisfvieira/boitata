// SPDX-License-Identifier: Apache-2.0
// solc: error Invalid array length, expected integer literal or constant expression
// minisol: reject type
// Constante bytes1 no tamanho de um array.
pragma solidity ^0.8.27;

contract C { bytes1 constant N = 0x02; uint8[N] a; }
