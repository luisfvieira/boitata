// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-TUPLE
// Desestruturação com o mesmo alvo duas vezes.
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (uint256 x) {
        (x, x) = (1, 2);
    }
}
