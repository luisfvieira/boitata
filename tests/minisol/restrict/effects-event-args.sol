// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-EFFECTS
// Argumentos de evento formam um grupo: dois efeitos.
pragma solidity ^0.8.0;

contract C {
    uint256 private n;

    event E(uint256 a, uint256 b);

    function f() internal returns (uint256) {
        n += 1;
        return n;
    }

    function h() public {
        emit E(f(), f());
    }
}
