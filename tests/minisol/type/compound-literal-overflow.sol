// SPDX-License-Identifier: Apache-2.0
// solc: error Operator += not compatible with types uint8 and int_const 300
// minisol: reject type
// x += 300 com x: uint8.
pragma solidity ^0.8.0;

contract C { function f(uint8 x) public pure returns (uint8) { x += 300; return x; } }
