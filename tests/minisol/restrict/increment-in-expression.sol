// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-ASSIGN-STMT
// Incremento dentro de expressão (++a + a: 3 no legado, 4 no via-IR).
pragma solidity ^0.8.0;

contract C {
    function f(uint8 a) public pure returns (uint8) {
        return ++a + a;
    }
}
