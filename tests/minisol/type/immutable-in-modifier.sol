// SPDX-License-Identifier: Apache-2.0
// solc: error Cannot write to immutable here
// minisol: reject type
// Modificador do construtor que atribui uma imutável.
pragma solidity ^0.8.0;

contract C { uint immutable x; modifier m() { x = 1; _; } constructor() m {} }
