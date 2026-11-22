// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-EVENT-ANON
// Evento anonymous.
pragma solidity ^0.8.0;

contract C {
    event E(uint256 a) anonymous;
}
