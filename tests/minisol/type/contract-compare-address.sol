// SPDX-License-Identifier: Apache-2.0
// solc: error cannot be applied to types contract I and address
// minisol: reject type
// Comparação entre tipo de contrato e address.
pragma solidity ^0.8.0;

interface I { function f() external; }
contract C { function g(I i, address j) public pure returns (bool) { return i == j; } }
