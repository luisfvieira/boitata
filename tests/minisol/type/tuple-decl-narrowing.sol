// SPDX-License-Identifier: Apache-2.0
// solc: error is not implicitly convertible to expected type
// minisol: reject type
// Os retornos só convertem implicitamente para os tipos declarados.
pragma solidity ^0.8.0;

contract C {
    function g() internal pure returns (uint256, bool) {
        return (1, true);
    }

    function f() public pure returns (uint8) {
        (uint8 a, ) = g();
        return a;
    }
}
