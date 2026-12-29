// SPDX-License-Identifier: Apache-2.0
// solc: error Initial value for constant variable has to be compile-time constant
// minisol: reject type
// Constante com valor de tempo de execução.
pragma solidity ^0.8.0;

contract C { uint constant A = block.number; }
