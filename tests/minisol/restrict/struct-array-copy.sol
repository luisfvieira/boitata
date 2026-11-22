// SPDX-License-Identifier: UNLICENSED
// solc: legacy-error Copying of type struct C.P memory[] memory to storage is not supported in legacy
// minisol: reject R-STRUCT-ARRAY-COPY
// Cópia de array de structs de memory para storage: só o gerador via-IR implementa.
pragma solidity ^0.8.0;

contract C {
    struct P {
        uint256 v;
    }

    P[] private items;

    function f(P[] memory m) public {
        items = m;
    }
}
