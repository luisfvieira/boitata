// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-SHADOW
// Declaração com nome predefinido.
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (uint256) {
        uint256 block = 1;
        return block;
    }
}
