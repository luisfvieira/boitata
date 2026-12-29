// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Alargamento implícito, tipo comum com literal (uint8 + 300 : uint16), conversões explícitas e limites.
pragma solidity ^0.8.0;

contract IntegerTypes {
    function widen(uint8 a, uint16 b, int8 c) public pure returns (uint32, int64) {
        uint32 s = a + b;
        int64 t = c;
        return (s, t);
    }

    function literalMobile(uint8 x) public pure returns (uint16) {
        return x + 300;
    }

    function explicitConv(uint32 a, int8 b) public pure returns (uint16, uint8, int16) {
        return (uint16(a), uint8(b), int16(b));
    }

    function limits() public pure returns (uint8, int8, int256) {
        return (type(uint8).max, type(int8).min, type(int256).max);
    }

    function compare(uint8 x) public pure returns (bool) {
        return x == 300;
    }
}
