// SPDX-License-Identifier: UNLICENSED
// solc: error cannot be applied to types contract I and contract J
// minisol: reject type
// Comparação entre tipos de contrato distintos.
pragma solidity ^0.8.0;

interface I { function f() external; }
interface J { function f() external; }
contract C { function g(I i, J j) public pure returns (bool) { return i == j; } }
