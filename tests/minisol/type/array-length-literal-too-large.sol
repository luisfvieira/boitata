// SPDX-License-Identifier: UNLICENSED
// solc: error Array length too large, maximum is 2**256 - 1
// minisol: reject type
// Tamanho de array literal igual a 2**256.
pragma solidity ^0.8.27;

contract C { uint8[115792089237316195423570985008687907853269984665640564039457584007913129639936] a; }
