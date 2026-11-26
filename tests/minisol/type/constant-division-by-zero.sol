// SPDX-License-Identifier: UNLICENSED
// solc: error Division by zero
// minisol: reject type
// Divisão por uma constante nula numa função: o solc avalia a divisão porque os dois operandos são formados por literais e constantes.
pragma solidity ^0.8.0;

contract C {
    uint256 constant Z = 0;

    function f() public pure returns (uint256) {
        return 7 / (Z + 0);
    }
}
