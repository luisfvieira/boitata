// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-RECURSIVE-STRUCT
// Struct recursiva através de array dinâmico.
pragma solidity ^0.8.0;

contract C {
    struct Node {
        uint256 value;
        Node[] children;
    }

    Node private root;
}
