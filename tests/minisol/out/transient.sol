// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject OUT-TRANSIENT
// Armazenamento transiente.
pragma solidity ^0.8.28;

contract C {
    uint256 transient lock;

    function f() public {
        lock = 1;
    }
}
