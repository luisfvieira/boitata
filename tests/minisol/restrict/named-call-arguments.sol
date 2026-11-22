// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-NAMED-ARGS
// Argumentos nomeados em chamada de função.
pragma solidity ^0.8.0;

contract C {
    function add(uint256 a, uint256 b) internal pure returns (uint256) {
        return a + b;
    }

    function f() public pure returns (uint256) {
        return add({b: 2, a: 1});
    }
}
