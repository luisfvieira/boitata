// SPDX-License-Identifier: Apache-2.0
// solc: error Arithmetic error when computing constant value
// minisol: reject type
// Operando de uma divisão avaliada que transborda o tipo, mesmo num bloco unchecked.
pragma solidity ^0.8.0;

contract C {
    uint8 constant A = 255;

    function f() public pure returns (uint256) {
        unchecked {
            return 1 / (A + 1);
        }
    }
}
