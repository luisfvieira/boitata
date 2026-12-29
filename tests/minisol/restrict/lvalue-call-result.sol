// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-LVALUE
// Alvo que começa numa chamada.
pragma solidity ^0.8.0;

contract C {
    struct S {
        uint256 a;
    }

    function g() internal pure returns (S memory) {
        return S(1);
    }

    function f() public pure {
        g().a = 2;
    }
}
