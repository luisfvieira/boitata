// SPDX-License-Identifier: Apache-2.0
// solc: error Explicit type conversion not allowed from "address payable" to "uint160"
// minisol: reject type
// address payable não converte direto para uint160.
pragma solidity ^0.8.0;

contract C { function f(address payable a) public pure returns (uint160) { return uint160(a); } }
