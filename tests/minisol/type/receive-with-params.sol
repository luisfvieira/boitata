// SPDX-License-Identifier: Apache-2.0
// solc: error Receive ether function cannot take parameters.
// minisol: reject type
// receive com parâmetros.
pragma solidity ^0.8.0;

contract C { receive(uint x) external payable {} }
