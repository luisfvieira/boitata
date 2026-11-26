// SPDX-License-Identifier: UNLICENSED
// solc: error Cannot write to immutable here
// minisol: reject type
// Uma função chamada pelo construtor não pode atribuir uma imutável.
pragma solidity ^0.8.0;

contract C {
    uint256 immutable x;

    constructor() {
        set();
    }

    function set() internal {
        x = 1;
    }
}
