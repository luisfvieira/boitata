// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-ARRAY-LITERAL
// Literal de array.
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (uint256) {
        uint256[3] memory a = [uint256(1), 2, 3];
        return a[0];
    }
}
