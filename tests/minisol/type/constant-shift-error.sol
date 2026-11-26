// SPDX-License-Identifier: UNLICENSED
// solc: error Arithmetic error when computing constant value
// minisol: reject type
// Na avaliação de uma divisão, um deslocamento que sai do tipo é um erro, embora em tempo de execução trunque.
pragma solidity ^0.8.0;

contract C {
    uint8 constant B = 128;

    function f() public pure returns (uint256) {
        return 1 / (B << 1);
    }
}
