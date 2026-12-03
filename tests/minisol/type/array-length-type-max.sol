// SPDX-License-Identifier: UNLICENSED
// solc: error Invalid array length, expected integer literal or constant expression
// minisol: reject type
// type(T).max no tamanho de um array.
pragma solidity ^0.8.27;

contract C { uint8[type(uint8).max] a; }
