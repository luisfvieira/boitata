// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject OUT-FREE-FUNCTION
// Função de nível de arquivo.
pragma solidity ^0.8.0;

function twice(uint256 x) pure returns (uint256) {
    return 2 * x;
}

contract C {
    function f(uint256 x) public pure returns (uint256) {
        return twice(x);
    }
}
