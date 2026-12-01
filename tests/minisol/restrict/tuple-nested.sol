// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-TUPLE
// Tuplas aninhadas.
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (uint256 a, uint256 b, uint256 c) {
        ((a, b), c) = ((1, 2), 3);
    }
}
