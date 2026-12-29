// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject OUT-UDVT
// Tipo valor definido pelo usuário.
pragma solidity ^0.8.0;

type Price is uint256;

contract C {
    function f(Price p) public pure returns (uint256) {
        return Price.unwrap(p);
    }
}
