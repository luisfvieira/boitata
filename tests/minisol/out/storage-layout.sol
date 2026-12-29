// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject OUT-STORAGE-LAYOUT
// Layout de storage customizado.
pragma solidity ^0.8.29;

contract C layout at 100 {
    uint256 private x;
}
