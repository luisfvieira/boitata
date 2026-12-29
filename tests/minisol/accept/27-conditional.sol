// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Condicional com literais (tipos móveis), tipos diferentes e aninhamento.
pragma solidity ^0.8.0;

contract Conditional {
    function pick(bool c) public pure returns (uint16) {
        return c ? 1 : 300;
    }

    function pickVar(bool c, uint8 small, uint16 big) public pure returns (uint16) {
        return c ? small : big;
    }

    function nested(uint256 x) public pure returns (uint256) {
        return x < 10 ? 0 : x < 100 ? 1 : 2;
    }
}
