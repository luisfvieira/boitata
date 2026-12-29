// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Constantes (com operadores, conversões, ?:, enum, min/max, índice de bytesN, declaradas depois, públicas, em unchecked) e imutáveis (atribuídas várias vezes no construtor, em desvio e laço, lidas no construtor e em funções view).
pragma solidity ^0.8.27;

contract ConstImmut {
    enum Kind { A, B, C }

    uint8 constant LATER = EARLY + 1;
    uint8 constant EARLY = 2;
    uint256 public constant LIMIT = 10 ** 3;
    uint16 constant WIDE = EARLY;
    int8 constant NEG = -EARLY_INT;
    int8 constant EARLY_INT = 5;
    bool constant FLAG = LIMIT > 5 && !false;
    uint8 constant PICK = FLAG ? 1 : 2;
    Kind constant K = Kind.B;
    uint8 constant TOP = type(uint8).max;
    bytes4 constant TAG = 0x01020304;
    bytes1 constant FIRST = TAG[0];
    uint256 constant HALF = LIMIT / 2;
    uint256 constant CONVERTED = uint256(TOP) + 1;

    address public immutable creator;
    uint256 public immutable start = block.number;
    uint64 immutable steps;
    uint256 public seenBefore;

    constructor(uint64 n) {
        seenBefore = steps;
        creator = msg.sender;
        steps = 1;
        for (uint64 i = 0; i < n; i++) {
            steps += 1;
        }
        if (n > 100) {
            steps = 100;
        }
        unchecked {
            steps = steps * 1;
        }
    }

    function values() public pure returns (uint256) {
        return LATER + WIDE + uint8(NEG + 10) + PICK + uint8(K) + TOP + HALF + CONVERTED + uint8(FIRST);
    }

    function wrapped() public pure returns (uint8) {
        unchecked {
            return TOP + 1;
        }
    }

    function stepCount() public view returns (uint64) {
        return steps;
    }
}
