// SPDX-License-Identifier: Apache-2.0
// solc: error Explicit type conversion not allowed from "int_const 1" to "address payable"
// minisol: reject type
// payable(1): só o literal 0 converte.
pragma solidity ^0.8.0;

contract C { function f() public pure returns (address payable) { return payable(1); } }
