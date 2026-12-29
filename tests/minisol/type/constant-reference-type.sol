// SPDX-License-Identifier: Apache-2.0
// solc: error Only constants of value type and byte array type are implemented
// minisol: reject type
// Constante de tipo array.
pragma solidity ^0.8.0;

contract C { uint256[] constant A; }
