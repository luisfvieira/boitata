// SPDX-License-Identifier: Apache-2.0
// solc: error Member "Gone" not found
// minisol: reject type
// Evento qualificado que a interface não declara.
pragma solidity ^0.8.27;

interface I { event Moved(uint256 amount); }

contract C {
    function f() public {
        emit I.Gone(1);
    }
}
