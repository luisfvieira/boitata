// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-CONST-EVAL
// Divisão avaliada cujo resultado não cabe no tipo: o solc não confere o resultado da divisão (ler N reverte com Panic 0x11).
pragma solidity ^0.8.0;

contract C {
    int8 constant M = -128;
    int8 constant N = M / -1;
}
