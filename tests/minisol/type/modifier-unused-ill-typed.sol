// SPDX-License-Identifier: UNLICENSED
// solc: error Return arguments not allowed
// minisol: reject type
// Modificador mal tipado, mesmo sem ser usado.
pragma solidity ^0.8.0;

contract C { modifier m() { return 1; _; } }
