// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-LITERAL
// Racional intermediário em expressão literal ((5/2)*2 = 5 no solc).
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (uint256) {
        return (5 / 2) * 2;
    }
}
