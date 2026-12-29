// SPDX-License-Identifier: Apache-2.0
// solc: error Receive ether function must be defined as "external".
// minisol: reject type
// receive public.
pragma solidity ^0.8.0;

contract C { receive() public payable {} }
