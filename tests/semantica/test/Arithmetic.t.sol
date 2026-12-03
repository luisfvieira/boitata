// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";

contract ArithmeticTarget {
    enum Three { A, B, C }

    function addU8(uint8 a, uint8 b) external pure returns (uint8) { return a + b; }
    function addU8Wrap(uint8 a, uint8 b) external pure returns (uint8) { unchecked { return a + b; } }
    function addI8(int8 a, int8 b) external pure returns (int8) { return a + b; }
    function subU(uint256 a, uint256 b) external pure returns (uint256) { return a - b; }
    function subUWrap(uint256 a, uint256 b) external pure returns (uint256) { unchecked { return a - b; } }
    function mulU(uint256 a, uint256 b) external pure returns (uint256) { return a * b; }
    function divI(int256 a, int256 b) external pure returns (int256) { return a / b; }
    function divIWrap(int256 a, int256 b) external pure returns (int256) { unchecked { return a / b; } }
    function modI(int256 a, int256 b) external pure returns (int256) { return a % b; }
    function divUWrap(uint256 a, uint256 b) external pure returns (uint256) { unchecked { return a / b; } }
    function modUWrap(uint256 a, uint256 b) external pure returns (uint256) { unchecked { return a % b; } }
    function powU8(uint8 a, uint256 e) external pure returns (uint8) { return a ** e; }
    function powU8Wrap(uint8 a, uint256 e) external pure returns (uint8) { unchecked { return a ** e; } }
    function powI8(int8 a, uint256 e) external pure returns (int8) { return a ** e; }
    function negI8(int8 a) external pure returns (int8) { return -a; }
    function negI8Wrap(int8 a) external pure returns (int8) { unchecked { return -a; } }
    function notI8(int8 a) external pure returns (int8) { return ~a; }
    function notU8(uint8 a) external pure returns (uint8) { return ~a; }
    function shlU8(uint8 a, uint256 s) external pure returns (uint8) { return a << s; }
    function shlI8(int8 a, uint256 s) external pure returns (int8) { return a << s; }
    function shrI8(int8 a, uint256 s) external pure returns (int8) { return a >> s; }
    function bitsI8(int8 a, int8 b) external pure returns (int8, int8, int8) { return (a & b, a | b, a ^ b); }
    function toU8(uint256 a) external pure returns (uint8) { return uint8(a); }
    function i8ToU8(int8 a) external pure returns (uint8) { return uint8(a); }
    function u8ToI8(uint8 a) external pure returns (int8) { return int8(a); }
    function i8ToI16(int8 a) external pure returns (int16) { return int16(a); }
    function i16ToI8(int16 a) external pure returns (int8) { return int8(a); }
    function bytesShrink(bytes4 a) external pure returns (bytes2) { return bytes2(a); }
    function bytesGrow(bytes2 a) external pure returns (bytes4) { return bytes4(a); }
    function bytesIndex(bytes4 a, uint256 i) external pure returns (bytes1) { return a[i]; }
    function bytesShl(bytes2 a, uint256 s) external pure returns (bytes2) { return a << s; }
    function u16ToBytes(uint16 a) external pure returns (bytes2) { return bytes2(a); }
    function toEnum(uint256 v) external pure returns (Three) { return Three(v); }
    function ltI(int8 a, int8 b) external pure returns (bool) { return a < b; }

    uint256 public lengthCalls;
    function bump() internal returns (bytes2) { lengthCalls += 1; return 0x1234; }
    function lengthOfCall() external returns (uint8) { return bump().length; }
    function lengthOfQuotient(uint16 x, uint16 y) external pure returns (uint8) { return bytes2(x / y).length; }
}

contract ArithmeticTest is Base {
    ArithmeticTarget internal t;

    function setUp() public {
        t = new ArithmeticTarget();
    }

    function a() internal view returns (address) {
        return address(t);
    }

    // Panic 0x11: estouro em modo checked; modo unchecked usa módulo 2^N.
    function test_checkedOverflow() public {
        expectPanic(a(), abi.encodeCall(t.addU8, (200, 100)), 0x11);
        expectReturn(a(), abi.encodeCall(t.addU8Wrap, (200, 100)), abi.encode(uint8(44)));
        expectPanic(a(), abi.encodeCall(t.addI8, (127, 1)), 0x11);
        expectPanic(a(), abi.encodeCall(t.addI8, (-128, -1)), 0x11);
        expectPanic(a(), abi.encodeCall(t.subU, (0, 1)), 0x11);
        expectReturn(a(), abi.encodeCall(t.subUWrap, (0, 1)), abi.encode(type(uint256).max));
        expectPanic(a(), abi.encodeCall(t.mulU, (2 ** 128, 2 ** 128)), 0x11);
    }

    // Divisão trunca em direção a zero; resto tem o sinal do dividendo; min / -1 estoura.
    function test_divisionAndModulo() public {
        expectReturn(a(), abi.encodeCall(t.divI, (-5, 2)), abi.encode(int256(-2)));
        expectReturn(a(), abi.encodeCall(t.modI, (-5, 2)), abi.encode(int256(-1)));
        expectReturn(a(), abi.encodeCall(t.modI, (5, -2)), abi.encode(int256(1)));
        expectPanic(a(), abi.encodeCall(t.divI, (type(int256).min, -1)), 0x11);
        expectReturn(a(), abi.encodeCall(t.divIWrap, (type(int256).min, -1)), abi.encode(type(int256).min));
    }

    // Panic 0x12: divisão ou resto por zero, mesmo em unchecked.
    function test_divisionByZero() public {
        expectPanic(a(), abi.encodeCall(t.divI, (1, 0)), 0x12);
        expectPanic(a(), abi.encodeCall(t.modI, (1, 0)), 0x12);
        expectPanic(a(), abi.encodeCall(t.divUWrap, (1, 0)), 0x12);
        expectPanic(a(), abi.encodeCall(t.modUWrap, (1, 0)), 0x12);
    }

    // Exponenciação: checked estoura; unchecked usa módulo 2^N; 0 ** 0 = 1; base com sinal.
    function test_exponentiation() public {
        expectPanic(a(), abi.encodeCall(t.powU8, (2, 8)), 0x11);
        expectReturn(a(), abi.encodeCall(t.powU8Wrap, (2, 8)), abi.encode(uint8(0)));
        expectReturn(a(), abi.encodeCall(t.powU8Wrap, (3, 6)), abi.encode(uint8(217)));
        expectReturn(a(), abi.encodeCall(t.powU8, (0, 0)), abi.encode(uint8(1)));
        expectReturn(a(), abi.encodeCall(t.powI8, (-2, 7)), abi.encode(int8(-128)));
        expectPanic(a(), abi.encodeCall(t.powI8, (-2, 8)), 0x11);
    }

    // Menos unário: -min estoura em checked e vale min em unchecked; ~x em complemento de dois.
    function test_unary() public {
        expectPanic(a(), abi.encodeCall(t.negI8, (-128)), 0x11);
        expectReturn(a(), abi.encodeCall(t.negI8Wrap, (-128)), abi.encode(int8(-128)));
        expectReturn(a(), abi.encodeCall(t.notI8, (5)), abi.encode(int8(-6)));
        expectReturn(a(), abi.encodeCall(t.notU8, (5)), abi.encode(uint8(250)));
        expectReturn(a(), abi.encodeCall(t.bitsI8, (-6, 3)), abi.encode(int8(2), int8(-5), int8(-7)));
    }

    // Deslocamentos nunca verificam estouro: truncam; >> com sinal arredonda para -infinito.
    function test_shifts() public {
        expectReturn(a(), abi.encodeCall(t.shlU8, (0x81, 1)), abi.encode(uint8(2)));
        expectReturn(a(), abi.encodeCall(t.shlU8, (1, 300)), abi.encode(uint8(0)));
        expectReturn(a(), abi.encodeCall(t.shlI8, (64, 1)), abi.encode(int8(-128)));
        expectReturn(a(), abi.encodeCall(t.shrI8, (-5, 1)), abi.encode(int8(-3)));
        expectReturn(a(), abi.encodeCall(t.shrI8, (-1, 300)), abi.encode(int8(-1)));
        expectReturn(a(), abi.encodeCall(t.shrI8, (5, 300)), abi.encode(int8(0)));
        expectReturn(a(), abi.encodeCall(t.bytesShl, (0x1234, 4)), abi.encode(bytes2(0x2340)));
    }

    // Conversões: truncamento, reinterpretação de sinal, extensão de sinal, bytes à direita.
    function test_conversions() public {
        expectReturn(a(), abi.encodeCall(t.toU8, (0x1ff)), abi.encode(uint8(0xff)));
        expectReturn(a(), abi.encodeCall(t.i8ToU8, (-1)), abi.encode(uint8(255)));
        expectReturn(a(), abi.encodeCall(t.u8ToI8, (255)), abi.encode(int8(-1)));
        expectReturn(a(), abi.encodeCall(t.i8ToI16, (-1)), abi.encode(int16(-1)));
        expectReturn(a(), abi.encodeCall(t.i16ToI8, (0x0180)), abi.encode(int8(-128)));
        expectReturn(a(), abi.encodeCall(t.bytesShrink, (0x12345678)), abi.encode(bytes2(0x1234)));
        expectReturn(a(), abi.encodeCall(t.bytesGrow, (0x1234)), abi.encode(bytes4(0x12340000)));
        expectReturn(a(), abi.encodeCall(t.u16ToBytes, (0x1234)), abi.encode(bytes2(0x1234)));
        expectReturn(a(), abi.encodeCall(t.ltI, (-1, 1)), abi.encode(true));
    }

    // Panic 0x32: índice fora de bytesN; Panic 0x21: conversão para enum fora do intervalo.
    function test_indexAndEnum() public {
        expectReturn(a(), abi.encodeCall(t.bytesIndex, (0x12345678, 1)), abi.encode(bytes1(0x34)));
        expectPanic(a(), abi.encodeCall(t.bytesIndex, (0x12345678, 4)), 0x32);
        expectReturn(a(), abi.encodeCall(t.toEnum, (2)), abi.encode(uint8(2)));
        expectPanic(a(), abi.encodeCall(t.toEnum, (3)), 0x21);
    }

    // b.length de bytesM avalia b: os efeitos e os reverts de b acontecem (a elaboração o
    // escreve com uma comparação que avalia b uma vez, ADR 0034). O mesmo fato é conferido no
    // interpretador ("bytesM.length avalia o operando", hs/solpbt-core/test).
    function test_bytesLengthEvaluatesOperand() public {
        expectReturn(a(), abi.encodeCall(t.lengthOfCall, ()), abi.encode(uint8(2)));
        require(t.lengthCalls() == 1, "bump() not evaluated");
        expectReturn(a(), abi.encodeCall(t.lengthOfQuotient, (6, 3)), abi.encode(uint8(2)));
        expectPanic(a(), abi.encodeCall(t.lengthOfQuotient, (1, 0)), 0x12);
    }
}
