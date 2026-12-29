// SPDX-License-Identifier: Apache-2.0
// solc: error Internal or recursive type is not allowed for public state variables
// minisol: reject type
// O getter devolveria em memória um campo struct que contém um mapeamento.
pragma solidity ^0.8.0;

contract C {
    struct In { uint256 a; mapping(uint256 => uint256) m; }
    struct Out { uint256 b; In inner; }
    Out public o;
}
