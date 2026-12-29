// SPDX-License-Identifier: Apache-2.0
// solc: error Invalid type, expected uint8 but got uint256
// minisol: reject type
// Tipos em returns do try devem ser idênticos.
pragma solidity ^0.8.0;

interface I { function g() external returns (uint8); } contract C { function f(I i) public { try i.g() returns (uint v) { } catch { } } }
