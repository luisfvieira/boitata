// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-SHADOW
// Local com o nome de um erro de nível de arquivo (o solc só avisa).
pragma solidity ^0.8.27;

error E();

contract C {
    function f() public pure returns (uint256) {
        uint256 E = 1;
        return E;
    }
}
