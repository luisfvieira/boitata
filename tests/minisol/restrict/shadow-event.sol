// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-SHADOW
// Local com o nome de um evento (o solc só avisa).
pragma solidity ^0.8.0;

contract C {
    event E();

    function f() public pure returns (uint256) {
        uint256 E = 1;
        return E;
    }
}
