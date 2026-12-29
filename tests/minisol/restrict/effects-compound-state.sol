// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-EFFECTS
// s += f() com s de estado vira s = s + f(): s não é estável.
pragma solidity ^0.8.0;

contract C {
    uint256 private s;

    function f() internal returns (uint256) {
        s = 10;
        return 1;
    }

    function h() public {
        s += f();
    }
}
