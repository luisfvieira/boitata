// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject OUT-LIBRARY
// Biblioteca com using for.
pragma solidity ^0.8.0;

library L {
    function twice(uint256 x) internal pure returns (uint256) {
        return 2 * x;
    }
}

contract C {
    using L for uint256;

    function f(uint256 x) public pure returns (uint256) {
        return x.twice();
    }
}
