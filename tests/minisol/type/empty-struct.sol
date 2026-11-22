// SPDX-License-Identifier: UNLICENSED
// solc: error Defining empty structs is disallowed
// minisol: reject type
// Struct sem campos.
pragma solidity ^0.8.0;

contract C { struct S { } }
