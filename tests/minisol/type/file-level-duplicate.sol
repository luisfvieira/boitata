// SPDX-License-Identifier: Apache-2.0
// solc: error Identifier already declared
// minisol: reject type
// Duas declarações de nível de arquivo com o mesmo nome.
pragma solidity ^0.8.27;

struct S { uint256 x; }

enum S { A }

contract C { }
