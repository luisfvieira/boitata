// SPDX-License-Identifier: UNLICENSED
// solc: error Member "K" not found or not visible
// minisol: reject type
// Constante de outro contrato pelo nome qualificado: só tipos, eventos e erros são visíveis.
pragma solidity ^0.8.27;

contract D { uint256 constant K = 3; }

contract C {
    function f() public pure returns (uint256) {
        return D.K;
    }
}
