// SPDX-License-Identifier: UNLICENSED
// solc: error Array length too large, maximum is 2**256 - 1
// minisol: reject type
// Array fixo com 2^256 elementos (o máximo é 2^256 - 1).
pragma solidity ^0.8.0;

contract C { uint8[2**256] a; }
