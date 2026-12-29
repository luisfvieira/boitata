// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// bytesN: literais, indexação, length (uint8), alargamento, conversão com uint de mesma largura, operadores (literal só à direita).
pragma solidity ^0.8.0;

contract FixedBytes {
    bytes32 public tag = "solpbt";
    bytes2 public pair = 0x1234;
    bytes4 public empty = 0;

    function access(bytes32 b, uint256 i) public pure returns (bytes1, uint8) {
        return (b[i], b.length);
    }

    function resize(bytes2 a) public pure returns (bytes4, bytes1) {
        return (bytes4(a), bytes1(a));
    }

    function implicitWiden(bytes1 a) public pure returns (bytes2) {
        return a;
    }

    function intConv(uint16 v) public pure returns (bytes2, uint16) {
        bytes2 b = bytes2(v);
        return (b, uint16(b));
    }

    function ops(bytes2 a, bytes1 b, uint8 s) public pure returns (bytes2, bytes2, bool) {
        return (a & b, a << s, a < b);
    }

    // literal à direita de um bytesM (à esquerda é erro: type/literal-left-bytes)
    function literalRight(bytes1 b) public pure returns (bytes1, bool) {
        return (b | 0x01, b == 0);
    }
}
