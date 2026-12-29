// SPDX-License-Identifier: Apache-2.0
// solc: error Arithmetic error when computing constant value
// minisol: reject type
// keccak256 de expressões constantes é constante (ADR 0026): com ele no divisor, o solc avalia
// as subexpressões do dividendo formadas por literais, constantes e operadores (ADR 0024), e
// 126 * CI não cabe em int8.
pragma solidity ^0.8.0;

contract C {
    int8 constant CI = -7;

    function f(int8 x) public pure returns (int8) {
        return (x + 126 * CI) / int8(uint8(uint256(keccak256(abi.encode(1)))));
    }
}
