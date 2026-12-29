// SPDX-License-Identifier: Apache-2.0
// solc: error Type containing a (nested) mapping is not allowed as event parameter type
// minisol: reject type
// Parâmetro de evento com mapeamento.
pragma solidity ^0.8.0;

contract C { struct S { mapping(uint256 => uint256) m; } event E(S s); }
