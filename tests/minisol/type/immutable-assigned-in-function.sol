// SPDX-License-Identifier: Apache-2.0
// solc: error Cannot write to immutable here
// minisol: reject type
// Imutável atribuída fora do construtor.
pragma solidity ^0.8.0;

contract C { uint immutable x; function f() public { x = 1; } }
