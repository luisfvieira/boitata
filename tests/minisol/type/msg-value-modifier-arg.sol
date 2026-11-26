// SPDX-License-Identifier: UNLICENSED
// solc: error "msg.value" and "callvalue()" can only be used in payable public functions
// minisol: reject type
// msg.value como argumento de modificador numa função pública que não é payable.
pragma solidity ^0.8.0;

contract C { modifier m(uint v) { _; } function f() public m(msg.value) {} }
