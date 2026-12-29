// SPDX-License-Identifier: Apache-2.0
// solc: error Different number of arguments in return statement than in returns declaration
// minisol: reject type
// return com mais valores que os retornos declarados.
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (uint256) {
        return (1, 2);
    }
}
