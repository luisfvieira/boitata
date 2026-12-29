// SPDX-License-Identifier: Apache-2.0
// solc: error Type containing a (nested) mapping is not allowed as error parameter type
// minisol: reject type
// Parâmetro de erro com mapeamento.
pragma solidity ^0.8.0;

contract C { struct S { mapping(uint256 => uint256) m; } error Er(S s); }
