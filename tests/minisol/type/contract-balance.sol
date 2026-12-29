// SPDX-License-Identifier: Apache-2.0
// solc: error Member "balance" not found
// minisol: reject type
// balance em tipo contrato (use address(c).balance).
pragma solidity ^0.8.0;

contract D {} contract C { function f(D d) public view returns (uint) { return d.balance; } }
