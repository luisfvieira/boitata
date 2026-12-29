// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-OVERLOAD
// Sobrecarga de eventos.
pragma solidity ^0.8.0;

contract C {
    event E(uint256 a);
    event E(bool b);
}
