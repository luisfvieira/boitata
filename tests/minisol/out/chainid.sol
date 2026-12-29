// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject OUT-ENV
// block.chainid.
pragma solidity ^0.8.0;

contract C {
    function f() public view returns (uint256) {
        return block.chainid;
    }
}
