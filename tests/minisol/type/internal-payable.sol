// SPDX-License-Identifier: UNLICENSED
// solc: error "internal" and "private" functions cannot be payable
// minisol: reject type
// Função interna payable.
pragma solidity ^0.8.0;

contract C { function g() internal payable {} }
