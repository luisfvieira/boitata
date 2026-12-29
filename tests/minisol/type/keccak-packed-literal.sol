// SPDX-License-Identifier: Apache-2.0
// solc: error Cannot perform packed encoding for a literal
// minisol: reject type
// Um literal (ou expressão literal) em abi.encodePacked não tem tipo (ADR 0026).
pragma solidity ^0.8.0;

contract C {
    function f(uint256 x) public pure returns (bytes32) {
        return keccak256(abi.encodePacked(x, 1 + 2));
    }
}
