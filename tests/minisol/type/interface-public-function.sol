// SPDX-License-Identifier: Apache-2.0
// solc: error Functions in interfaces must be declared external
// minisol: reject type
// Função pública em interface.
pragma solidity ^0.8.0;

interface I { function g() public; }
