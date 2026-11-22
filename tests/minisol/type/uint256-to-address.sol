// SPDX-License-Identifier: UNLICENSED
// solc: error Explicit type conversion not allowed from "uint256" to "address"
// minisol: reject type
// address só converte de uint160 e bytes20.
pragma solidity ^0.8.0;

contract C { function f(uint256 x) public pure returns (address) { return address(x); } }
