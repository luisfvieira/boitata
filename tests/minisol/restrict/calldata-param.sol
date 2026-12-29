// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-CALLDATA
// Parâmetro calldata.
pragma solidity ^0.8.0;

contract C {
    function f(uint256[] calldata a) external pure returns (uint256) {
        return a.length;
    }
}
