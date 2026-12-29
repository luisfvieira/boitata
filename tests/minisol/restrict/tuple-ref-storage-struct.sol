// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-TUPLE-REF
// Atribuição a partir de uma tupla com structs em storage: as gravações são da direita para a esquerda e leem a origem na gravação (Tuples: test_tupleStorageRightToLeft).
pragma solidity ^0.8.0;

contract C {
    struct S {
        uint256 a;
    }

    S internal s;
    S internal s2;

    function f() public {
        (s, s2) = (s2, s);
    }
}
