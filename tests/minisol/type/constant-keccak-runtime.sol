// SPDX-License-Identifier: Apache-2.0
// solc: error Initial value for constant variable has to be compile-time constant
// minisol: reject type
// keccak256 numa constante só de expressões constantes (ADR 0026).
pragma solidity ^0.8.0;

contract C {
    bytes32 constant H = keccak256(abi.encode(block.number));
}
