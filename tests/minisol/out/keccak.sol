// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject OUT-BUILTIN
// keccak256 de algo que não é abi.encode(...) nem abi.encodePacked(...) (ADR 0026).
pragma solidity ^0.8.0;

contract C {
    function f(uint256 x) public pure returns (bytes32) {
        return keccak256(abi.encodeWithSelector(bytes4(0x12345678), x));
    }
}
