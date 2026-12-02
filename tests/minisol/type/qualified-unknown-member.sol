// SPDX-License-Identifier: UNLICENSED
// solc: error Identifier not found or not unique
// minisol: reject type
// Nome qualificado de uma struct que o contrato não declara.
pragma solidity ^0.8.27;

contract D { struct S { uint256 x; } }

contract C {
    function f() public pure returns (uint256) {
        D.T memory t;
        return 0;
    }
}
