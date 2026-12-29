// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-HEX-STRING
// Literal hex"...".
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (bytes2) {
        return hex"1234";
    }
}
