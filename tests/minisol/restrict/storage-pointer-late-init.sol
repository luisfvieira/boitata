// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-STORAGE-INIT
// Ponteiro de storage declarado sem inicializador.
pragma solidity ^0.8.0;

contract C {
    struct Box {
        uint256 value;
    }

    Box private first;

    function f() public view returns (uint256) {
        Box storage b;
        b = first;
        return b.value;
    }
}
