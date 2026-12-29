// SPDX-License-Identifier: Apache-2.0
// solc: error "unchecked" blocks cannot be nested
// minisol: reject type
// unchecked aninhado.
pragma solidity ^0.8.0;

contract C { function f(uint a) public pure returns (uint) { unchecked { unchecked { return a + 1; } } } }
