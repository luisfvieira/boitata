// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-TERNARY-REF
// Condicional com ramos de tipo referência.
pragma solidity ^0.8.0;

contract C {
    struct S {
        uint256 a;
    }

    S private s;

    function f(bool c) public view returns (uint256) {
        S memory m = S(1);
        return (c ? s : m).a;
    }
}
