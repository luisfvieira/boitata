// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-STRING-STORAGE
// Ponteiro string storage numa local (ADR 0031): o MiniSol não tem ponteiros para string.
pragma solidity ^0.8.0;

contract C {
    string g = "x";

    function f() public returns (string memory) {
        string storage p = g;
        g = "y";
        return p;
    }
}
