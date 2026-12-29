// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-OVERLOAD
// Sobrecarga de funções.
pragma solidity ^0.8.0;

contract C {
    function f(uint256 a) public pure returns (uint256) {
        return a;
    }

    function f(bool b) public pure returns (bool) {
        return b;
    }
}
