// SPDX-License-Identifier: UNLICENSED
// solc: error Invalid array length, expected integer literal or constant expression
// minisol: reject type
// Imutável no tamanho de um array.
pragma solidity ^0.8.27;

contract C { uint256 immutable N = 3; uint8[N] a; }
