// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Resultado da chamada de baixo nível numa variável de estado bool e num imutável, este no construtor.
pragma solidity ^0.8.27;

contract C {
    bool immutable first;
    bool public last;

    constructor(address a) {
        (first, ) = a.call("");
    }

    function ping(address a) external {
        (last, ) = a.call{value: 0}("");
    }
}
