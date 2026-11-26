// SPDX-License-Identifier: UNLICENSED
// solc: error is not implicitly convertible to expected type
// minisol: reject type
// Tipo de contrato não converte implicitamente para address.
pragma solidity ^0.8.0;

interface I { function f() external; }
contract C { function g(I a) public pure returns (address) { return a; } }
