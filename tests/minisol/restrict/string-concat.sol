// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-STRING
// Operação sobre string (concat).
pragma solidity ^0.8.0;

contract C {
    function f(string memory a, string memory b) public pure returns (string memory) {
        return string.concat(a, b);
    }
}
