// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-TUPLE-REF
// Atribuição a partir de uma tupla com strings em storage (Tuples: test_tupleStorageRightToLeft).
pragma solidity ^0.8.0;

contract C {
    string internal a = "a";
    string internal b = "b";

    function f() public {
        (a, b) = (b, a);
    }
}
