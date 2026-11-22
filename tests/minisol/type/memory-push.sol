// SPDX-License-Identifier: UNLICENSED
// solc: error Member "push" is not available in uint256[] memory outside of storage
// minisol: reject type
// push em array de memory.
pragma solidity ^0.8.0;

contract C { function f() public pure { uint[] memory a = new uint[](2); a.push(1); } }
