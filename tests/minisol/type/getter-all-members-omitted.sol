// SPDX-License-Identifier: Apache-2.0
// solc: error The struct has all its members omitted
// minisol: reject type
// O getter de uma struct omite arrays e mapeamentos; sem outros campos, não devolveria nada.
pragma solidity ^0.8.0;

contract C {
    struct S { uint256[] xs; mapping(uint256 => uint256) m; }
    S public s;
}
