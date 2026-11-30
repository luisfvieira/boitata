// SPDX-License-Identifier: UNLICENSED
// solc: error Invalid rational number
// minisol: reject type
// Um literal em abi.encode recebe o tipo móvel, que não existe a partir de 2^256 (ADR 0026).
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (bytes32) {
        return keccak256(abi.encode(2 ** 256));
    }
}
