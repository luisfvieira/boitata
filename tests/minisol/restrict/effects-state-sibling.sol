// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-EFFECTS
// Chamada com efeito e leitura de estado no mesmo grupo: n pode ser lido antes ou depois de f().
pragma solidity ^0.8.0;

contract C {
    uint256 private n;

    function f() internal returns (uint256) {
        n += 1;
        return n;
    }

    function h() public returns (uint256) {
        return f() + n;
    }
}
