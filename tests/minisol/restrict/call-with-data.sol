// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-CALL
// Chamada de baixo nível com dados: só "" é aceito.
pragma solidity ^0.8.0;

contract C { function g(address a) public { a.call("x"); } }
