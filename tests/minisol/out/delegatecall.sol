// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject OUT-ADDRESS-MEMBER
// delegatecall.
pragma solidity ^0.8.0;

contract C {
    function f(address a) public returns (bool) {
        (bool ok, ) = a.delegatecall("");
        return ok;
    }
}
