// SPDX-License-Identifier: UNLICENSED
// solc: error Type bool is not implicitly convertible to expected type uint256.
// minisol: reject type
// O resultado da chamada de baixo nível é bool.
pragma solidity ^0.8.0;

contract C { function f(address a) public { (uint ok, ) = a.call(""); } }
