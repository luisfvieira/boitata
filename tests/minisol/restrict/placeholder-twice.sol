// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-PLACEHOLDER
// Dois placeholders: legado e via-IR divergem.
pragma solidity ^0.8.0;

contract C {
    modifier m() {
        _;
        _;
    }

    function f() public m {}
}
