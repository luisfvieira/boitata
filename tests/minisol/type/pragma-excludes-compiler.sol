// SPDX-License-Identifier: Apache-2.0
// solc: error Source file requires different compiler version
// minisol: reject type
// Pragma de versão que exclui o compilador 0.8.39: o parser verifica a expressão de versão.
pragma solidity ^0.7.0;

contract C {}
