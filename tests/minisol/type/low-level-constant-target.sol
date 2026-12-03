// SPDX-License-Identifier: UNLICENSED
// solc: error Cannot assign to a constant variable
// minisol: reject type
// Resultado da chamada de baixo nível numa constante.
pragma solidity ^0.8.27;

contract C {
    bool constant OK = true;

    function f(address a) public {
        (OK, ) = a.call("");
    }
}
