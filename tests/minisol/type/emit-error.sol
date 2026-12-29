// SPDX-License-Identifier: Apache-2.0
// solc: error Expression has to be an event invocation
// minisol: reject type
// emit de um erro customizado.
pragma solidity ^0.8.0;

contract C { error Er(); function f() public { emit Er(); } }
