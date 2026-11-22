// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-TUPLE
// Desestruturação com alvos que não são nomes de variáveis.
pragma solidity ^0.8.0;

contract C {
    uint256[2] private a;

    function f() public {
        (a[0], a[1]) = (1, 2);
    }
}
