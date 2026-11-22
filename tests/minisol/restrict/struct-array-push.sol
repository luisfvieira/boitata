// SPDX-License-Identifier: UNLICENSED
// solc: legacy-error Copying of type struct C.P memory[] memory to storage is not supported in legacy
// minisol: reject R-STRUCT-ARRAY-COPY
// push de uma struct que contém array de structs vindo de memory: idem.
pragma solidity ^0.8.0;

contract C {
    struct P {
        uint256 v;
    }

    struct Q {
        P[] ps;
    }

    Q[] private items;

    function f(Q memory q) public {
        items.push(q);
    }
}
