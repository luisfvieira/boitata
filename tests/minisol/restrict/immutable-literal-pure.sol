// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-IMMUT-PURE
// O solc aceita ler em uma função pure uma imutável cujo inicializador é um literal, mesmo que o construtor a reatribua; o MiniSol exige view.
pragma solidity ^0.8.0;

contract C {
    uint256 immutable x = 1;

    constructor() {
        x = 2;
    }

    function f() public pure returns (uint256) {
        return x;
    }
}
