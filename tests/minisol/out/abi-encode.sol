// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject OUT-ABI
// abi.encode.
pragma solidity ^0.8.0;

contract C {
    function f(uint256 x) public pure returns (uint256) {
        return abi.encode(x).length;
    }
}
