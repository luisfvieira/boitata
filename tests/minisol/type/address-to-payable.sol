// SPDX-License-Identifier: UNLICENSED
// solc: error is not implicitly convertible to expected type
// minisol: reject type
// address não converte implicitamente para address payable.
pragma solidity ^0.8.0;

contract C { function f(address a) public pure returns (address payable) { return a; } }
