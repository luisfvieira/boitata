// SPDX-License-Identifier: UNLICENSED
// solc: error Immutable variables cannot have a non-value type
// minisol: reject type
// Imutável de tipo referência.
pragma solidity ^0.8.0;

contract C { string immutable s = "a"; }
