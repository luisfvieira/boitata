// SPDX-License-Identifier: Apache-2.0
// solc: error Explicit type conversion not allowed from "contract I" to "contract J".
// minisol: reject type
// Conversão entre tipos de contrato distintos (sem herança).
pragma solidity ^0.8.0;

interface I { function f() external; }
interface J { function f() external; }
contract C { function g(I a) public pure returns (J) { return J(a); } }
