// SPDX-License-Identifier: Apache-2.0
// solc: error has a cyclic dependency via
// minisol: reject type
// Dependência cíclica entre constantes.
pragma solidity ^0.8.0;

contract C {
    uint8 constant A = B + 1;
    uint8 constant B = A;
}
