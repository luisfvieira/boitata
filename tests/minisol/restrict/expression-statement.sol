// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-EXPR-STMT
// Comando-expressão que não é chamada.
pragma solidity ^0.8.0;

contract C {
    function f(uint256 x) public pure {
        x + 1;
    }
}
