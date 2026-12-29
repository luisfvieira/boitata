// SPDX-License-Identifier: Apache-2.0
// solc: error Arithmetic error when computing constant value
// minisol: reject type
// Com o dividendo constante, o solc avalia também as subexpressões do divisor, inclusive as
// dos argumentos de keccak256 (ADR 0024, ADR 0026): 126 * CI não cabe em int8.
pragma solidity ^0.8.0;

contract C {
    int8 constant CI = -7;

    function f() public pure returns (int8) {
        return 2 / int8(uint8(uint256(keccak256(abi.encode(126 * CI)))));
    }
}
