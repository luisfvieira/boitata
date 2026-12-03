// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Tamanho de array dado por expressão constante: constantes (inclusive int8 e uma que usa outra declarada depois dela), operadores, divisão inteira de constantes tipadas, literais hexadecimais e com expoente; em variáveis de estado, campos, valores de mapeamento, locais, parâmetros e retornos; b.length de bytesM sobre um nome e uma chamada; resultado da chamada de baixo nível numa variável de estado.
pragma solidity ^0.8.27;

contract Lengths {
    uint256 constant N = M * 2;
    uint256 constant M = 2;
    int8 constant SMALL = 3;
    uint256 constant FIVE = 5;

    struct Ring {
        uint64[N] slots;
        uint8 head;
    }

    uint8[N] public fixedN;
    uint8[2 * N + 1] public odd;
    uint8[SMALL] public small;
    uint8[FIVE / 2] public half;
    uint8[0x10 >> 2] public shifted;
    uint8[1e1 - 2 ** 3] public mixed;
    Ring internal ring;
    mapping(uint256 => uint16[N]) internal rows;
    bool public lastOk;
    uint256 public bumps;

    function lengths() external view returns (uint256, uint256, uint256, uint256, uint256, uint256) {
        return (fixedN.length, odd.length, small.length, half.length, shifted.length, mixed.length);
    }

    function locals(uint8[N] memory input) external pure returns (uint8[N] memory out, uint256 n) {
        uint8[N * 2] memory twice;
        for (uint256 i = 0; i < N; i++) {
            twice[i] = input[i];
            out[i] = input[i] + 1;
        }
        n = twice.length;
    }

    function bump() internal returns (bytes4) {
        bumps += 1;
        return 0x01020304;
    }

    function bytesLength(bytes32 b) external returns (uint8, uint8) {
        return (b.length, bump().length);
    }

    function ping(address to) external {
        (lastOk, ) = to.call("");
    }
}
