// SPDX-License-Identifier: UNLICENSED
// solc: error Invalid array length, expected integer literal or constant expression
// minisol: reject type
// Constante com conversão explícita no inicializador, usada no tamanho de um array.
pragma solidity ^0.8.27;

contract C { uint256 constant N = uint256(3); uint8[N] a; }
