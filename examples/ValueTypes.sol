// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Tipos valor e operadores do primeiro incremento da F3b (ADR 0009): intN, bytesM, aritmética
/// com sinal, potência, deslocamentos, operações bit a bit, conversões, acesso a byte e o
/// condicional. Cada função tem um único retorno (tuplas ficam para outro incremento). Os
/// resultados esperados estão em hs/solpbt-core/test e, confirmados no EVM, em
/// tests/semantica/test/ExamplesF3b.t.sol.
contract ValueTypes {
    int16 public last;

    function quotient(int8 a, int8 b) public pure returns (int8) {
        return a / b;
    }

    function remainder(int8 a, int8 b) public pure returns (int8) {
        return a % b;
    }

    function negate(int8 a) public pure returns (int8) {
        return -a;
    }

    function negateUnchecked(int8 a) public pure returns (int8) {
        unchecked {
            return -a;
        }
    }

    function power(uint8 b, uint8 e) public pure returns (uint8) {
        return b ** e;
    }

    function powerUnchecked(int8 b, uint256 e) public pure returns (int8) {
        unchecked {
            return b ** e;
        }
    }

    function shiftLeft(int16 a, uint8 n) public pure returns (int16) {
        return a << n;
    }

    function shiftRight(int16 a, uint8 n) public pure returns (int16) {
        return a >> n;
    }

    function bitAnd(int8 a, int8 b) public pure returns (int8) {
        return a & b;
    }

    function bitOr(int8 a, int8 b) public pure returns (int8) {
        return a | b;
    }

    function bitXor(int8 a, int8 b) public pure returns (int8) {
        return a ^ b;
    }

    function bitNot(int8 a) public pure returns (int8) {
        return ~a;
    }

    function byteAt(bytes2 x, uint256 i) public pure returns (bytes1) {
        return x[i];
    }

    function widen(bytes2 x) public pure returns (bytes4) {
        return x;
    }

    function narrow(bytes2 x) public pure returns (bytes1) {
        return bytes1(x);
    }

    function bytesToUint(bytes2 x) public pure returns (uint16) {
        return uint16(x);
    }

    function toUint16(int16 a) public pure returns (uint16) {
        return uint16(a);
    }

    function toInt8(int16 a) public pure returns (int8) {
        return int8(a);
    }

    function toInt256(int16 a) public pure returns (int256) {
        return a;
    }

    function choose(bool c, uint8 a, uint8 b) public pure returns (uint8) {
        return c ? a : b;
    }

    function store(int16 v) public {
        last = v - 1;
    }
}

/// Contrato de teste (F11b): `boitata test examples/ValueTypes.sol` chama cada property_* com
/// argumentos gerados (um revert descarta o caso).
contract ValueTypesTest {
    ValueTypes public immutable vt;

    constructor(ValueTypes v) {
        vt = v;
    }

    /// A divisão e o resto recompõem o dividendo.
    function property_quotientRemainder(int8 a, int8 b) public view returns (bool) {
        int16 q = vt.quotient(a, b);
        return q * b + vt.remainder(a, b) == a;
    }

    function property_doubleNegation(int8 a) public view returns (bool) {
        return vt.negate(vt.negate(a)) == a;
    }

    function property_xorInvolution(int8 a, int8 b) public view returns (bool) {
        return vt.bitXor(vt.bitXor(a, b), b) == a;
    }

    /// Converter para bytes1 guarda o primeiro byte.
    function property_narrowKeepsFirstByte(bytes2 x) public view returns (bool) {
        return vt.narrow(x) == vt.byteAt(x, 0);
    }
}
