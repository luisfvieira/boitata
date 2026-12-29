// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject OUT-INHERITANCE
// Herança.
pragma solidity ^0.8.0;

contract A {
    uint256 public x;
}

contract B is A {
    function set() public {
        x = 1;
    }
}
