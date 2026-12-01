// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-TERNARY-REF
// Condicional com ramos string (string não é tipo valor no Solidity).
pragma solidity ^0.8.0;

contract C {
    function f(bool c, string memory s) public pure returns (string memory) {
        return c ? "a" : s;
    }
}
