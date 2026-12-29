// SPDX-License-Identifier: Apache-2.0
// solc: error Array with zero length specified
// minisol: reject type
// Tamanho de array zero dado por uma constante.
pragma solidity ^0.8.27;

contract C { uint256 constant N = 0; uint8[N] a; }
