// SPDX-License-Identifier: Apache-2.0
// solc: error Try can only be used with external function calls
// minisol: reject type
// try com chamada interna.
pragma solidity ^0.8.0;

contract C { function g() public {} function f() public { try g() { } catch { } } }
