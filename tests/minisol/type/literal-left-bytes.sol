// SPDX-License-Identifier: UNLICENSED
// solc: error Built-in binary operator | cannot be applied to types int_const 1 and bytes1
// minisol: reject type
// Um literal à esquerda de um bytesM é um erro (bin, seção de operadores): o solc tipa a
// operação pelo operando da esquerda. b | 0x01 é aceito (accept/04-fixed-bytes).
pragma solidity ^0.8.0;

contract C {
    function f(bytes1 b) public pure returns (bytes1) {
        return 0x01 | b;
    }
}
