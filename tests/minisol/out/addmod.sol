// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject OUT-BUILTIN
// addmod (ordem de avaliação dos argumentos difere entre os geradores).
pragma solidity ^0.8.0;

contract C {
    function f(uint256 a, uint256 b, uint256 m) public pure returns (uint256) {
        return addmod(a, b, m);
    }
}
