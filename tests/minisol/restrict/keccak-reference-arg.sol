// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-KECCAK-VALUE
// Os argumentos de abi.encode e abi.encodePacked em keccak256 são de tipo valor (ADR 0026):
// structs e arrays ficam de fora.
pragma solidity ^0.8.0;

contract C {
    struct S {
        uint256 x;
    }

    function f(uint256[] memory xs) public pure returns (bytes32) {
        S memory s = S(1);
        return keccak256(abi.encode(s, xs));
    }
}
