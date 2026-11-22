// SPDX-License-Identifier: UNLICENSED
// solc: error Variable declarations can only be used inside blocks
// minisol: reject type
// Declaração como corpo direto de if (o mesmo vale para while): o solc exige um bloco.
pragma solidity ^0.8.0;

contract C {
    function f(bool c) public pure returns (uint) {
        if (c) uint x = 1;
        return 0;
    }
}
