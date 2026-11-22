// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject OUT-BUILTIN
// keccak256 (e abi.encodePacked).
pragma solidity ^0.8.0;

contract C {
    function f(uint256 x) public pure returns (bytes32) {
        return keccak256(abi.encodePacked(x));
    }
}
