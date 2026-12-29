// SPDX-License-Identifier: Apache-2.0
// solc: error is not implicitly convertible to expected type
// minisol: reject type
// Resultado da chamada de baixo nível numa variável de estado que não é bool.
pragma solidity ^0.8.27;

contract C {
    uint256 n;

    function f(address a) public {
        (n, ) = a.call("");
    }
}
