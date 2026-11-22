// SPDX-License-Identifier: UNLICENSED
// solc: error can only be used in payable constructors
// minisol: reject type
// msg.value em construtor não payable.
pragma solidity ^0.8.0;

contract C { uint x; constructor() { x = msg.value; } }
