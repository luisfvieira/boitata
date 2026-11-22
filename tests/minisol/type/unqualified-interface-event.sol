// SPDX-License-Identifier: UNLICENSED
// solc: error Undeclared identifier
// minisol: reject type
// Evento de interface emitido sem qualificação.
pragma solidity ^0.8.0;

interface I { event T(uint a); } contract C { function f() public { emit T(1); } }
