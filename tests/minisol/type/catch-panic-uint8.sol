// SPDX-License-Identifier: Apache-2.0
// solc: error Expected `catch Panic(uint ...) { ... }`.
// minisol: reject type
// A cláusula Panic liga um uint256.
pragma solidity ^0.8.0;

interface I { function f() external; }
contract C { function g(I i) public { try i.f() {} catch Panic(uint8 c) {} } }
