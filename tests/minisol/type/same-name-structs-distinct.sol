// SPDX-License-Identifier: Apache-2.0
// solc: error is not implicitly convertible to expected type
// minisol: reject type
// Structs de mesmo nome em contratos diferentes são tipos diferentes: A.S não converte para B.S.
pragma solidity ^0.8.27;

contract A {
    struct S { uint256 x; }

    function f() external pure returns (S memory r) {
        r = S(1);
    }
}

contract B {
    struct S { uint256 x; }

    A public a;

    function g() external view returns (uint256) {
        S memory s = a.f();
        return s.x;
    }
}
