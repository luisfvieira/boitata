// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject OUT-FREE-FUNCTION
// Constante de nível de arquivo.
pragma solidity ^0.8.0;

uint256 constant LIMIT = 10;

contract C {
    function f() public pure returns (uint256) {
        return LIMIT;
    }
}
