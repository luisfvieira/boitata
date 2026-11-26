// SPDX-License-Identifier: UNLICENSED
// solc: error "msg.value" and "callvalue()" can only be used in payable public functions
// minisol: reject type
// msg.value num fallback que não é payable (F-Fb, ADR 0019).
pragma solidity ^0.8.0;

contract C { uint x; fallback() external { x = msg.value; } }
