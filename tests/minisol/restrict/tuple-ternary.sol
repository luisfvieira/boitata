// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-TUPLE
// Tupla como ramo do condicional.
pragma solidity ^0.8.0;

contract C {
    function f(bool c) public pure returns (uint256 a, uint256 b) {
        (a, b) = c ? (1, 2) : (3, 4);
    }
}
