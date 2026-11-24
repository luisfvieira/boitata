// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Literais como operandos: comparação entre literais com tipo comum, literal deslocado ou elevado
// por um não literal (tipo uint256), expoente literal e tipo comum com literal (x + 300 é uint16).
pragma solidity ^0.8.0;

contract LiteralOperands {
    function same() public pure returns (bool) {
        return 1 == 1;
    }

    function shifted(uint8 n) public pure returns (uint256) {
        return 1 << n;
    }

    function powered(uint8 n) public pure returns (int256) {
        return -2 ** n;
    }

    function squared(uint256 x) public pure returns (uint256) {
        return x ** 2;
    }

    function widened(uint8 x) public pure returns (uint16) {
        return x + 300;
    }
}
