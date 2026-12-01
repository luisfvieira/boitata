// SPDX-License-Identifier: UNLICENSED
// solc: error Expected primary expression
// minisol: reject type
// Uma desestruturação tem pelo menos um alvo.
pragma solidity ^0.8.0;

contract C {
    function g() internal pure returns (uint256, bool) {
        return (1, true);
    }

    function f() public pure {
        (, ) = g();
    }
}
