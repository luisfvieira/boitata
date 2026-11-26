// SPDX-License-Identifier: UNLICENSED
// solc: error Identifier already declared
// minisol: reject type
// Evento e erro com o mesmo nome.
pragma solidity ^0.8.0;

contract C { event E(); error E(); }
