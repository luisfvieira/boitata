// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject OUT-FIXED
// Ponto fixo (o solc aceita declarar, mas não implementa as operações).
pragma solidity ^0.8.0;

contract C {
    ufixed128x18 private rate;
}
