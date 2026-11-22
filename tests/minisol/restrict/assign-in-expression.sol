// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-ASSIGN-STMT
// Atribuição encadeada.
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (uint256) {
        uint256 x;
        uint256 y;
        x = y = 1;
        return x + y;
    }
}
