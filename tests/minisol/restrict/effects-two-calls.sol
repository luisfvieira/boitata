// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-EFFECTS
// Duas chamadas com efeito no mesmo grupo: a ordem de f() e g() não é especificada.
pragma solidity ^0.8.0;

contract C {
    uint256 private n;

    function f() internal returns (uint256) {
        n += 1;
        return n;
    }

    function g() internal returns (uint256) {
        n *= 2;
        return n;
    }

    function h() public returns (uint256) {
        return f() + g();
    }
}
