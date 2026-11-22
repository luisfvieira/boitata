// SPDX-License-Identifier: UNLICENSED
// solc: error Enum with no members is not allowed
// minisol: reject type
// Enum sem membros.
pragma solidity ^0.8.0;

contract C { enum E { } }
