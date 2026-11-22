// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-SHADOW
// Parâmetro que sombreia variável de estado.
pragma solidity ^0.8.0;

contract C {
    uint256 private x;

    function f(uint256 x) public pure returns (uint256) {
        return x;
    }
}
