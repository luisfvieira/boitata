// SPDX-License-Identifier: UNLICENSED
// solc: error cannot be applied to types literal_string
// minisol: reject type
// Literal de string à esquerda de um bytesM, como os literais numéricos.
pragma solidity ^0.8.0;

contract C {
    function f(bytes2 b) public pure returns (bool) {
        return "ab" == b;
    }
}
