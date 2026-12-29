// SPDX-License-Identifier: Apache-2.0
// solc: error Invalid array length, expected integer literal or constant expression
// minisol: reject type
// Constante de outro contrato no tamanho de um array.
pragma solidity ^0.8.27;

contract D { uint256 constant N = 2; }

contract C { uint8[D.N] a; }
