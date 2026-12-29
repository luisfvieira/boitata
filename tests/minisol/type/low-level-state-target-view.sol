// SPDX-License-Identifier: Apache-2.0
// solc: error Function cannot be declared as view
// minisol: reject type
// Resultado da chamada de baixo nível numa variável de estado, numa função view.
pragma solidity ^0.8.27;

contract C {
    bool ok;

    function f(address a) public view {
        (ok, ) = a.call("");
    }
}
