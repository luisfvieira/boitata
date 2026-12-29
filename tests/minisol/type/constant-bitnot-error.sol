// SPDX-License-Identifier: Apache-2.0
// solc: error Arithmetic error when computing constant value
// minisol: reject type
// Na avaliação de uma divisão, ~ de um valor sem sinal é um erro (o solc calcula -z-1).
pragma solidity ^0.8.0;

contract C {
    uint256 constant Z = 0;

    function f() public pure returns (uint256) {
        return 1 / ~Z;
    }
}
