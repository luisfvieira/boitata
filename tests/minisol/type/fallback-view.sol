// SPDX-License-Identifier: Apache-2.0
// solc: error Fallback function must be payable or non-payable, but is "view".
// minisol: reject type
// fallback view.
pragma solidity ^0.8.0;

contract C { fallback() external view {} }
