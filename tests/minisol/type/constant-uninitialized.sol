// SPDX-License-Identifier: Apache-2.0
// solc: error Uninitialized "constant" variable
// minisol: reject type
// Constante sem inicializador.
pragma solidity ^0.8.0;

contract C { uint8 constant A; }
