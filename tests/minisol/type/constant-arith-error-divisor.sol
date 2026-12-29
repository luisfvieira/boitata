// SPDX-License-Identifier: Apache-2.0
// solc: error Arithmetic error when computing constant value
// minisol: reject type
// Com um dividendo avaliável e um divisor constante, o solc avalia também as subexpressões do
// divisor, mesmo sob uma conversão explícita (ADR 0024).
pragma solidity ^0.8.0;

contract C {
    int8 constant CI = -7;

    function f() public pure returns (int8) {
        return 2 / int8(126 * CI);
    }
}
