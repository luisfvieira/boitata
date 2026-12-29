// SPDX-License-Identifier: Apache-2.0
// solc: error Only one receive function is allowed.
// minisol: reject type
// Dois receive no mesmo contrato.
pragma solidity ^0.8.0;

contract C { receive() external payable {} receive() external payable {} }
