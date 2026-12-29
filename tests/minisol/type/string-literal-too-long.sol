// SPDX-License-Identifier: Apache-2.0
// solc: error Literal is larger than the type
// minisol: reject type
// Um literal de string só converte para um bytesM em que cabe.
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (bytes3) {
        bytes3 b = "abcd";
        return b;
    }
}
