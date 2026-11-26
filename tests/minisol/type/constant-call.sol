// SPDX-License-Identifier: UNLICENSED
// solc: error Initial value for constant variable has to be compile-time constant
// minisol: reject type
// Constante inicializada com uma chamada a uma função pura.
pragma solidity ^0.8.0;

contract C {
    uint256 constant A = g();

    function g() internal pure returns (uint256) {
        return 3;
    }
}
