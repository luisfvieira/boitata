// SPDX-License-Identifier: Apache-2.0
// solc: error is not implicitly convertible to expected type
// minisol: reject type
// O condicional de dois literais de string tem tipo string memory, não um literal: não converte para bytesM.
pragma solidity ^0.8.0;

contract C {
    function f(bool c) public pure returns (bytes2) {
        return c ? "a" : "bc";
    }
}
