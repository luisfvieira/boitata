// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-SHADOW
// Local que sombreia outra local (o solc só avisa).
pragma solidity ^0.8.0;

contract C {
    function f(uint256 a) public pure returns (uint256) {
        uint256 b = a;
        {
            uint256 b = 2;
            return b;
        }
    }
}
