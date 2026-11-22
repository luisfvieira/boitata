// SPDX-License-Identifier: UNLICENSED
// solc: error Receive ether function must be payable
// minisol: reject type
// receive não payable.
pragma solidity ^0.8.0;

contract C { receive() external {} }
