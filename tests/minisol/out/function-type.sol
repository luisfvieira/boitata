// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject OUT-FUNCTION-TYPE
// Tipo função.
pragma solidity ^0.8.0;

contract C {
    function run(function (uint256) internal pure returns (uint256) g, uint256 x) internal pure returns (uint256) {
        return g(x);
    }
}
