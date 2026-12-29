// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";

/// Fatos de execução das formas de literal que a EDSL produz (F5, ADR 0020); o caso do corpus é
/// tests/minisol/accept/37-edsl-literals.sol.
contract EdslLiterals {
    uint16 constant B = 10000;
    uint16 constant D = B / uint16(20);
    uint16 constant Z = B / uint16(0);
    uint8 constant O = uint8(200) + 100;
    uint64 constant P = uint64(2) ** 40;
    uint16 constant Q = 6 / uint16(B);
    int8 constant CI = -7;
    uint16 constant Y = uint16(B) / 0;

    function folded(uint8 x) external pure returns (uint8) {
        return uint8(200) + 100 + x * 0;
    }

    function negative() external pure returns (int8) {
        return int8(-5) + -3;
    }

    function mask(bytes2 b) external pure returns (bytes2) {
        return b & 0x00ff;
    }

    function constants() external pure returns (uint64) {
        return D + Q + P;
    }

    function divisionAtUse() external pure returns (uint16) {
        return Z;
    }

    function overflowAtUse() external pure returns (uint8) {
        return O;
    }

    function convertedDividend() external pure returns (uint16) {
        return Y;
    }

    function convertedOperand(int8 x) external pure returns (int8) {
        return (x + int8(CI) * 126) / 2;
    }
}

contract EdslTest is Base {
    EdslLiterals internal c;

    function setUp() public {
        c = new EdslLiterals();
    }

    /// Um literal com o tipo explícito não é dobrado com outro literal: a soma é feita na
    /// execução e transborda com Panic(0x11), também numa constante.
    function test_typedLiteralsNotFolded() public {
        expectPanic(address(c), abi.encodeCall(EdslLiterals.folded, (1)), 0x11);
        expectPanic(address(c), abi.encodeCall(EdslLiterals.overflowAtUse, ()), 0x11);
    }

    /// Um divisor convertido para o próprio tipo não é avaliado na compilação: a divisão é feita
    /// na execução (Panic(0x12) para zero) e dá o mesmo valor que a divisão entre constantes.
    function test_typedDivisorAtRuntime() public {
        expectPanic(address(c), abi.encodeCall(EdslLiterals.divisionAtUse, ()), 0x12);
        expectReturn(address(c), abi.encodeCall(EdslLiterals.constants, ()),
            abi.encode(uint64(500 + 0 + 2 ** 40)));
    }

    /// Uma constante convertida para o próprio tipo não tem valor na avaliação da compilação
    /// (ADR 0024): com ela no dividendo ou ao lado de um literal, nada é avaliado, e a divisão
    /// por zero (Panic(0x12)) e o estouro (Panic(0x11)) acontecem na execução.
    function test_convertedConstantAtRuntime() public {
        expectPanic(address(c), abi.encodeCall(EdslLiterals.convertedDividend, ()), 0x12);
        expectPanic(address(c), abi.encodeCall(EdslLiterals.convertedOperand, (0)), 0x11);
    }

    /// Literais negativos e bytesN com todos os dígitos.
    function test_negativeAndBytesLiterals() public {
        expectReturn(address(c), abi.encodeCall(EdslLiterals.negative, ()), abi.encode(int8(-8)));
        expectReturn(address(c), abi.encodeCall(EdslLiterals.mask, (bytes2(0x1234))),
            abi.encode(bytes2(0x0034)));
    }
}
