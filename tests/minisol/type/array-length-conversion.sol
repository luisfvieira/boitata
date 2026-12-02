// SPDX-License-Identifier: UNLICENSED
// solc: error Invalid array length, expected integer literal or constant expression
// minisol: reject type
// Conversão explícita no tamanho de um array.
pragma solidity ^0.8.27;

contract C { uint8[uint256(3)] a; }
