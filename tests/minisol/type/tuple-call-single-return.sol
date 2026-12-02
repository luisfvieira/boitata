// SPDX-License-Identifier: UNLICENSED
// solc: error Different number of components on the left hand side (2) than on the right hand side (1)
// minisol: reject type
// Desestruturação de uma chamada com um só retorno.
pragma solidity ^0.8.0;

contract C {
    function g() internal pure returns (uint256) {
        return 1;
    }

    function f() public pure returns (uint256) {
        (uint256 a, ) = g();
        return a;
    }
}
