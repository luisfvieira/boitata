// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-STRING-STORAGE
// Parâmetro string storage numa função interna (ADR 0031).
pragma solidity ^0.8.0;

contract C {
    string g;

    function h(string storage p) internal view returns (string memory) {
        return p;
    }

    function f() public view returns (string memory) {
        return h(g);
    }
}
