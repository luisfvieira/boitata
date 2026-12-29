// SPDX-License-Identifier: Apache-2.0
// solc: error Identifier already declared
// minisol: reject type
// Struct de nível de arquivo com o nome de um contrato.
pragma solidity ^0.8.27;

struct C { uint256 x; }

contract C { }
