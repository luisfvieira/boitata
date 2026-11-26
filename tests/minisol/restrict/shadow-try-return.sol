// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-SHADOW
// Nome de returns de try igual ao de uma local visível (o solc só avisa).
pragma solidity ^0.8.0;

interface I { function f() external returns (uint); }
contract C { function g(I i) public { uint x; try i.f() returns (uint x) {} catch {} } }
