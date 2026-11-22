// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Aritmética checked, divisão com sinal, potência, bits, deslocamentos e lógica.
pragma solidity ^0.8.0;

contract Arithmetic {
    function checked(uint256 a, uint256 b) public pure returns (uint256 sum, uint256 diff, uint256 prod) {
        sum = a + b;
        diff = a - b;
        prod = a * b;
    }

    function division(int256 a, int256 b) public pure returns (int256 quot, int256 rem) {
        quot = a / b;
        rem = a % b;
    }

    function power(uint8 base, uint256 e) public pure returns (uint8) {
        return base ** e;
    }

    function bits(uint16 a, uint16 b) public pure returns (uint16, uint16, uint16, uint16) {
        return (a & b, a | b, a ^ b, ~a);
    }

    function shifts(uint256 a, uint8 n) public pure returns (uint256, uint256, uint256) {
        return (a << n, a >> n, 1 << n);
    }

    function logic(bool p, bool q) public pure returns (bool) {
        return !p || (q && p != q);
    }
}
