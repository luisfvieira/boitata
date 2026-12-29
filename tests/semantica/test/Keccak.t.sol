// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";

interface IKey {
    function key() external view returns (uint256);
}

/// Fatos de execução de keccak256(abi.encode*(...)) com argumentos de tipo valor (F11a,
/// ADR 0026): a codificação de cada tipo e os valores do hash que `coq/Keccak.v` confere.
contract KeccakFacts {
    enum Color { Red, Green, Blue }

    uint8 constant SMALL = 3;

    /// abi.encode: uma palavra de 32 bytes por valor.
    function encodeWords() external pure returns (bytes memory) {
        return abi.encode(uint8(255), int16(-2), true, bytes3(0x010203), address(0x1234), Color.Blue,
            IKey(address(0x5678)));
    }

    /// abi.encode de literais: o tipo móvel, estendido à palavra.
    function encodeLiterals() external pure returns (bytes memory) {
        return abi.encode(-1, 300, 0xff);
    }

    /// abi.encodePacked: cada valor no tamanho do seu tipo.
    function packedWidths() external pure returns (bytes memory) {
        return abi.encodePacked(uint8(255), int16(-2), true, bytes3(0x010203), address(0x1234),
            Color.Blue, IKey(address(0x5678)), uint256(1));
    }

    /// Expressões com tipo em abi.encodePacked: constantes, type(T).max e ?: de literais (o
    /// tipo comum dos tipos móveis).
    function packedTyped(bool b) external pure returns (bytes memory) {
        return abi.encodePacked(SMALL, type(uint8).max, b ? 1 : 2, b ? 1 : 300);
    }

    function hashEmptyEncode() external pure returns (bytes32) {
        return keccak256(abi.encode());
    }

    function hashEmptyPacked() external pure returns (bytes32) {
        return keccak256(abi.encodePacked());
    }

    function hashAbc() external pure returns (bytes32) {
        return keccak256(abi.encodePacked(bytes3(0x616263)));
    }

    /// 136 bytes, um bloco inteiro da esponja (o preenchimento ocupa um bloco a mais).
    function hashBlock(uint256 a, uint256 b, uint256 c, uint256 d, uint64 e) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(a, b, c, d, e));
    }

    function hashPacked(uint8 a, int16 b) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(a, b));
    }
}

contract KeccakTest is Base {
    KeccakFacts internal k = new KeccakFacts();

    function test_encodeWords() public view {
        assertEq(k.encodeWords(), bytes.concat(
            hex"00000000000000000000000000000000000000000000000000000000000000ff",
            hex"fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe",
            hex"0000000000000000000000000000000000000000000000000000000000000001",
            hex"0102030000000000000000000000000000000000000000000000000000000000",
            hex"0000000000000000000000000000000000000000000000000000000000001234",
            hex"0000000000000000000000000000000000000000000000000000000000000002",
            hex"0000000000000000000000000000000000000000000000000000000000005678"));
        assertEq(k.encodeLiterals(), bytes.concat(
            hex"ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
            hex"000000000000000000000000000000000000000000000000000000000000012c",
            hex"00000000000000000000000000000000000000000000000000000000000000ff"));
    }

    function test_packedWidths() public view {
        assertEq(k.packedWidths(), bytes.concat(
            hex"ff", hex"fffe", hex"01", hex"010203",
            hex"0000000000000000000000000000000000001234", hex"02",
            hex"0000000000000000000000000000000000005678",
            hex"0000000000000000000000000000000000000000000000000000000000000001"));
        assertEq(k.packedTyped(true), hex"03ff010001");
        assertEq(k.packedTyped(false), hex"03ff02012c");
    }

    function test_keccakValues() public view {
        assertEq(k.hashEmptyEncode(), 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470);
        assertEq(k.hashEmptyPacked(), 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470);
        assertEq(k.hashAbc(), 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45);
        // os bytes 0, 1, ..., 135 (o vetor keccak_136 de coq/Keccak.v)
        assertEq(k.hashBlock(
            0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f,
            0x202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f,
            0x404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f,
            0x606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f,
            0x8081828384858687),
            0x7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e);
        assertEq(k.hashPacked(255, -2), keccak256(hex"fffffe"));
    }

    function assertEq(bytes memory a, bytes memory b) internal pure {
        require(keccak256(a) == keccak256(b), "bytes differ");
    }

    function assertEq(bytes32 a, bytes32 b) internal pure {
        require(a == b, "bytes32 differ");
    }
}
