// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Múltiplos retornos, desestruturação com componente omitido, troca e retorno de chamada com tupla.
pragma solidity ^0.8.0;

contract Tuples {
    function pair() public pure returns (uint256, bool) {
        return (1, true);
    }

    function triple() internal pure returns (uint256, bool, uint256) {
        return (1, true, 2);
    }

    function destructure() public pure returns (uint256) {
        (uint256 a, , uint256 c) = triple();
        return a + c;
    }

    function swap(uint256 x, uint256 y) public pure returns (uint256, uint256) {
        (x, y) = (y, x);
        return (x, y);
    }

    function forward() public pure returns (uint256, bool) {
        return pair();
    }

    function assignExisting() public pure returns (uint256 first, bool flag) {
        (first, flag) = pair();
    }
}
