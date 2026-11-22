// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject OUT-CREATE
// Criação de contrato por contrato.
pragma solidity ^0.8.0;

contract D {}

contract C {
    function f() public returns (address) {
        return address(new D());
    }
}
