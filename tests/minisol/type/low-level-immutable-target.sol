// SPDX-License-Identifier: UNLICENSED
// solc: error Cannot write to immutable here
// minisol: reject type
// Resultado da chamada de baixo nível num imutável, fora do construtor.
pragma solidity ^0.8.27;

contract C {
    bool immutable ok;

    constructor() {
        ok = true;
    }

    function f(address a) public {
        (ok, ) = a.call("");
    }
}
