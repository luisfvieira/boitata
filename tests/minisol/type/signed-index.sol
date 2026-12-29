// SPDX-License-Identifier: Apache-2.0
// solc: error Type int256 is not implicitly convertible to expected type uint256
// minisol: reject type
// Índice de array com sinal.
pragma solidity ^0.8.0;

contract C { uint[] a; function f(int i) public view returns (uint) { return a[i]; } }
