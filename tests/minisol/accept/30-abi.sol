// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Valores profundos na fronteira ABI (incremento 3c, ADR 0013): parâmetros e retornos em
// memory em funções public e external e no construtor, e getters que devolvem um campo struct
// por inteiro (os arrays e mapeamentos do primeiro nível são omitidos).
pragma solidity ^0.8.0;

contract Abi {
    struct Inner {
        uint256 w;
        uint256[] list;
    }

    struct Outer {
        uint256 v;
        Inner inner;
        uint256[] skipped;
    }

    Outer public outer;
    Outer[] public outers;
    uint8[][] public grid;

    constructor(Inner memory i, uint8[] memory row) {
        outer.inner = i;
        grid.push(row);
    }

    function set(Outer memory o) public {
        outer = o;
    }

    function inner() external view returns (Inner memory) {
        return outer.inner;
    }

    function pair(uint256[2] memory xs, uint256[][] memory yss) public pure returns (uint256[2] memory, uint256) {
        return (xs, yss.length);
    }
}
