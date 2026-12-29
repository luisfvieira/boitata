// SPDX-License-Identifier: Apache-2.0
// solc: error Arithmetic error when computing constant value
// minisol: reject type
// Com um divisor constante, o solc avalia toda subexpressão do dividendo formada por literais,
// constantes e operadores, mesmo ao lado de uma variável (ADR 0024): 126 * CI não cabe em int8.
pragma solidity ^0.8.0;

contract C {
    int8 constant CI = -7;

    function f(int8 x) public pure returns (int8) {
        return (x + 126 * CI) / 2;
    }
}
