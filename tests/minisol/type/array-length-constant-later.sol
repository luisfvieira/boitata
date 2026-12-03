// SPDX-License-Identifier: UNLICENSED
// solc: error Invalid array length, expected integer literal or constant expression
// minisol: reject type
// Constante usada no tamanho de um array antes da sua declaração (numa função declarada antes dela).
pragma solidity ^0.8.27;

contract C {
    function f() public pure returns (uint256) {
        uint8[N] memory m;
        return m.length;
    }

    uint256 constant N = 2;
}
