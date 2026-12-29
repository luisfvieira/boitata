// SPDX-License-Identifier: Apache-2.0
// solc: error Function declared as pure, but this expression (potentially) reads from the environment or state and thus requires "view"
// minisol: reject type
// Ler uma imutável atribuída no construtor exige view.
pragma solidity ^0.8.0;

contract C {
    uint256 immutable x;

    constructor() {
        x = 1;
    }

    function f() public pure returns (uint256) {
        return x;
    }
}
