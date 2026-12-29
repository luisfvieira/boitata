// SPDX-License-Identifier: Apache-2.0
// solc: error Cannot set option "value" on a non-payable function type
// minisol: reject type
// Opção value em função não payable.
pragma solidity ^0.8.0;

interface I { function g() external; } contract C { function f(I i) public { i.g{value: 1}(); } }
