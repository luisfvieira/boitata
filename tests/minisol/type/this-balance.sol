// SPDX-License-Identifier: Apache-2.0
// solc: error Member "balance" not found
// minisol: reject type
// this.balance: o saldo é de address(this).
pragma solidity ^0.8.0;

contract C { function f() public view returns (uint) { return this.balance; } }
