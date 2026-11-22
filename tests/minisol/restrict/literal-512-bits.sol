// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-LITERAL
// Valor literal intermediário com mais de 512 bits (o solc aceita).
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (uint256) {
        return 2**600 / 2**500;
    }
}
