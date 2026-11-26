// SPDX-License-Identifier: UNLICENSED
// solc: error Modulo zero
// minisol: reject type
// Resto por uma expressão constante nula no inicializador de outra constante.
pragma solidity ^0.8.0;

contract C {
    uint256 constant TWO = 2;
    uint256 constant R = 5 % (TWO - 2);
}
