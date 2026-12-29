// SPDX-License-Identifier: Apache-2.0
// solc: error This modifier uses "msg.value" or "callvalue()" and thus the constructor has to be payable
// minisol: reject type
// Modificador que usa msg.value num construtor que não é payable.
pragma solidity ^0.8.0;

contract C { modifier m() { require(msg.value > 0); _; } constructor() m {} }
