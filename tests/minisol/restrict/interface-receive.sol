// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-INTERFACE-RECEIVE
// receive declarado em interface.
pragma solidity ^0.8.0;

interface I {
    receive() external payable;
}
