// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-PLACEHOLDER
// Placeholder dentro de laço.
pragma solidity ^0.8.0;

contract C {
    modifier m() {
        for (uint256 i = 0; i < 2; i++) {
            _;
        }
    }

    function f() public m {}
}
