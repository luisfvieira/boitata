// SPDX-License-Identifier: UNLICENSED
// solc: error More than 3 indexed arguments for event
// minisol: reject type
// Evento com quatro parâmetros indexed.
pragma solidity ^0.8.0;

contract C { event E(uint indexed a, uint indexed b, uint indexed c, uint indexed d); }
