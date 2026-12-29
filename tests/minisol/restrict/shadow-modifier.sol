// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-SHADOW
// Local com o nome de um modificador (o solc só avisa).
pragma solidity ^0.8.0;

contract C { modifier m() { _; } function f() public pure m returns (uint) { uint m = 1; return m; } }
