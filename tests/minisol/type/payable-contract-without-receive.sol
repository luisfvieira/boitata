// SPDX-License-Identifier: Apache-2.0
// solc: error Explicit type conversion not allowed from "contract D" to "address payable"
// minisol: reject type
// payable(c) com c sem receive.
pragma solidity ^0.8.0;

contract D {} contract C { function f(D d) public pure returns (address payable) { return payable(d); } }
