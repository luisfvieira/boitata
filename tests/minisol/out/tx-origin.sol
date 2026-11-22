// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject OUT-ENV
// tx.origin.
pragma solidity ^0.8.0;

contract C {
    function f() public view returns (address) {
        return tx.origin;
    }
}
