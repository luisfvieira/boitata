// SPDX-License-Identifier: UNLICENSED
// solc: error cannot be applied to types int_const 2 and int_const 4000
// minisol: reject type
// Literal acima do limite do solc.
pragma solidity ^0.8.0;

contract C { function f() public pure returns (uint) { return 2**4000 / 2**3900; } }
