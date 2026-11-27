// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// As formas de literal que a EDSL produz (F5, ADR 0020): um literal com o tipo explícito ao lado
// de outro literal não é dobrado (uint8(200) + 100 transborda na execução, não na compilação),
// um divisor convertido para o próprio tipo não é avaliado na compilação (B / uint16(0) compila),
// literais negativos são o menos unário (int8(-5)), literais bytesN têm todos os dígitos e a base
// de ** tem o tipo explícito. Execução: tests/semantica/test/Edsl.t.sol; as mesmas formas se
// elaboram em hs/solpbt-edsl/test (Residual).
pragma solidity ^0.8.0;

contract EdslLiterals {
    uint16 constant B = 10000;
    uint16 constant D = B / uint16(20);
    uint16 constant Z = B / uint16(0);
    uint8 constant O = uint8(200) + 100;
    uint64 constant P = uint64(2) ** 40;
    uint16 constant Q = 6 / uint16(B);

    function folded(uint8 x) public pure returns (uint8) {
        return uint8(200) + 100 + x * 0;
    }

    function negative() public pure returns (int8) {
        return int8(-5) + -3;
    }

    function mask(bytes2 b) public pure returns (bytes2) {
        return b & 0x00ff;
    }

    function constants() public pure returns (uint64) {
        return D + Q + P;
    }

    function divisionAtUse() public pure returns (uint16) {
        return Z;
    }

    function overflowAtUse() public pure returns (uint8) {
        return O;
    }

    function choose(bool b) public pure returns (int8) {
        return b ? int8(1) : int8(-1);
    }
}
