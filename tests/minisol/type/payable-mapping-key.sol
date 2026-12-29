// SPDX-License-Identifier: Apache-2.0
// solc: error Expected '=>' but got 'payable'
// minisol: reject type
// A chave de um mapeamento não pode ser address payable.
pragma solidity ^0.8.0;

contract C { mapping(address payable => uint) m; }
