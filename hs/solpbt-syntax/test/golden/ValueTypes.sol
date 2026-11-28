// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

contract ValueTypes {
    int16 public last;

    function quotient(int8 a, int8 b) public pure returns (int8 r) {
        return a / b;
    }

    function remainder(int8 a, int8 b) public pure returns (int8 r) {
        return a % b;
    }

    function negate(int8 a) public pure returns (int8 r) {
        return -a;
    }

    function negateUnchecked(int8 a) public pure returns (int8 r) {
        unchecked {
            return -a;
        }
    }

    function power(uint8 b, uint8 e) public pure returns (uint8 r) {
        return b ** e;
    }

    function powerUnchecked(int8 b, uint256 e) public pure returns (int8 r) {
        unchecked {
            return b ** e;
        }
    }

    function shiftLeft(int16 a, uint8 n) public pure returns (int16 r) {
        return a << n;
    }

    function shiftRight(int16 a, uint8 n) public pure returns (int16 r) {
        return a >> n;
    }

    function bitAnd(int8 a, int8 b) public pure returns (int8 r) {
        return a & b;
    }

    function bitOr(int8 a, int8 b) public pure returns (int8 r) {
        return a | b;
    }

    function bitXor(int8 a, int8 b) public pure returns (int8 r) {
        return a ^ b;
    }

    function bitNot(int8 a) public pure returns (int8 r) {
        return ~a;
    }

    function byteAt(bytes2 x, uint256 i) public pure returns (bytes1 r) {
        return x[i];
    }

    function widen(bytes2 x) public pure returns (bytes4 r) {
        return bytes4(x);
    }

    function narrow(bytes2 x) public pure returns (bytes1 r) {
        return bytes1(x);
    }

    function bytesToUint(bytes2 x) public pure returns (uint16 r) {
        return uint16(x);
    }

    function toUint16(int16 a) public pure returns (uint16 r) {
        return uint16(a);
    }

    function toInt8(int16 a) public pure returns (int8 r) {
        return int8(a);
    }

    function toInt256(int16 a) public pure returns (int256 r) {
        return int256(a);
    }

    function choose(bool c, uint8 a, uint8 b) public pure returns (uint8 r) {
        return c ? a : b;
    }

    function store(int16 v) public {
        last = v - 1;
    }
}
