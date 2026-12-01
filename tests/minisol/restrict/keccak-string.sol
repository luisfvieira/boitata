// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-KECCAK-VALUE
// keccak256 de uma string (ADR 0031): os argumentos de abi.encode e abi.encodePacked são tipos valor.
pragma solidity ^0.8.0;

contract C {
    function f(string memory s) public pure returns (bytes32) {
        return keccak256(abi.encodePacked(s));
    }
}
