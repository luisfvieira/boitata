// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-PUSH
// Uso do valor devolvido por push().
pragma solidity ^0.8.0;

contract C {
    struct S {
        uint256 x;
    }

    S[] private a;

    function f() public {
        a.push().x = 1;
    }
}
