// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject OUT-BYTES
// bytes dinâmico.
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (uint256) {
        bytes memory b = new bytes(2);
        return b.length;
    }
}
