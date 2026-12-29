// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-SHADOW
// Local com o nome de uma constante (o solc só avisa).
pragma solidity ^0.8.0;

contract C {
    uint256 constant A = 1;

    function f() public pure returns (uint256) {
        uint256 A = 2;
        return A;
    }
}
