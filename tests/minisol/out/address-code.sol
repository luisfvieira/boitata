// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject OUT-ADDRESS-MEMBER
// Membro code de address.
pragma solidity ^0.8.0;

contract C {
    function f(address a) public view returns (uint256) {
        return a.code.length;
    }
}
