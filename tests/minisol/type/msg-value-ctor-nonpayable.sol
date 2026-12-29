// SPDX-License-Identifier: Apache-2.0
// solc: error "msg.value" and "callvalue()" can only be used in payable constructors
// minisol: reject type
// msg.value em construtor que não é payable.
pragma solidity ^0.8.0;

contract C { uint x; constructor() { x = msg.value; } }
