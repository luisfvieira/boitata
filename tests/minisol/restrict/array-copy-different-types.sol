// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-ARRAY-COPY
// Cópia de uint[3] memory para uint[] storage (tipos diferentes).
pragma solidity ^0.8.0;

contract C {
    uint256[] private s;

    function f(uint256[3] memory a) public {
        s = a;
    }
}
