// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-SHADOW
// Struct de contrato com o nome de uma struct de nível de arquivo (o solc só avisa).
pragma solidity ^0.8.27;

struct S { uint256 x; }

contract C {
    struct S { uint256 y; }

    S internal s;
}
