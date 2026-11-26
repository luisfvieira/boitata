// SPDX-License-Identifier: UNLICENSED
// solc: error Uninitialized "constant" variable
// minisol: reject type
// Constante sem inicializador.
pragma solidity ^0.8.0;

contract C { uint8 constant A; }
