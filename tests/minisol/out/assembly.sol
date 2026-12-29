// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject OUT-ASSEMBLY
// Assembly inline.
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (uint256 r) {
        assembly {
            r := 1
        }
    }
}
