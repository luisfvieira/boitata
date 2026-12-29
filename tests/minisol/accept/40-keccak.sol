// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// keccak256(abi.encode(...)) e keccak256(abi.encodePacked(...)) com argumentos de tipo valor
// (F11a, ADR 0026): literais com o tipo móvel em abi.encode; em abi.encodePacked, expressões
// com tipo (constantes, type(T).max, ?: com literais, conversões); enums, contratos, this,
// address payable; listas vazias; hash aninhado; em constantes, imutáveis, funções pure e como
// chave de mapeamento.
pragma solidity ^0.8.0;

contract Keccak {
    enum Color { Red, Green }

    uint8 constant SMALL = 3;
    bytes32 constant H = keccak256(abi.encode(uint256(1)));
    bytes32 immutable seed;
    mapping(bytes32 => uint256) public slots;

    constructor(uint256 s) {
        seed = keccak256(abi.encodePacked(s, msg.sender));
    }

    function literals() public pure returns (bytes32) {
        return keccak256(abi.encode(1, -1, 300, 0xff, true));
    }

    function packed(uint8 a, int16 b, bool c, bytes3 d, address e, Color k) public pure returns (bytes32) {
        return keccak256(abi.encodePacked(a, b, c, d, e, k));
    }

    function typedForms(bool b) public pure returns (bytes32) {
        return keccak256(abi.encodePacked(SMALL, type(uint8).max, b ? 1 : 2, uint16(7), Color.Green));
    }

    function addresses(address payable p) public view returns (bytes32) {
        return keccak256(abi.encodePacked(this, p, address(this)));
    }

    function emptyEncode() public pure returns (bytes32) {
        return keccak256(abi.encode());
    }

    function emptyPacked() public pure returns (bytes32) {
        return keccak256(abi.encodePacked());
    }

    function nested(uint256 x) public pure returns (bytes32) {
        return keccak256(abi.encodePacked(keccak256(abi.encode(x)), x, H));
    }

    function env() public view returns (bytes32) {
        return keccak256(abi.encode(block.timestamp, msg.sender, block.prevrandao, seed));
    }

    function store(uint256 a) public {
        slots[keccak256(abi.encode(a))] = a;
    }
}
