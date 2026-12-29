// SPDX-License-Identifier: Apache-2.0
// solc: error Cannot assign to a constant variable
// minisol: reject type
// Atribuição a uma constante.
pragma solidity ^0.8.0;

contract C {
    uint8 constant A = 1;

    function f() public {
        A = 2;
    }
}
