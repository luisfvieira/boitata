// SPDX-License-Identifier: Apache-2.0
// solc: error Identifier not found or not unique
// minisol: reject type
// Struct de outro contrato usada sem qualificação.
pragma solidity ^0.8.27;

contract D { struct S { uint256 x; } }

contract C {
    function f() public pure returns (uint256) {
        S memory s = S(1);
        return s.x;
    }
}
