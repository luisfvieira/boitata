// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-TUPLE-REF
// Atribuição a partir de uma tupla com objetos em memória: o MiniSol só aceita componentes de tipo valor.
pragma solidity ^0.8.0;

contract C {
    struct S {
        uint256 a;
    }

    function f() public pure returns (uint256) {
        S memory m1 = S(1);
        S memory m2 = S(2);
        (m1, m2) = (m2, m1);
        return m1.a;
    }
}
