// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Desestruturação (F13b): componente omitido no início, conversão dos retornos, retorno de tupla com conversão, chamada externa com vários retornos, ponteiro de storage, string e troca de locais.
pragma solidity ^0.8.0;

interface IPair {
    function pair() external view returns (uint8, bool);
}

contract Destructuring {
    struct S {
        uint256 a;
    }

    S internal s;
    string internal name = "n";

    function two() internal pure returns (uint8, bool) {
        return (1, true);
    }

    function widen() public pure returns (uint256, bool) {
        (uint256 a, bool b) = two();
        return (a, b);
    }

    function leading() public pure returns (bool) {
        (, bool b) = two();
        return b;
    }

    function forward() public pure returns (uint256, bool) {
        return two();
    }

    function literals() public pure returns (uint8, bool) {
        return (1, true);
    }

    function external_(IPair p) public view returns (uint256) {
        (uint8 x, bool y) = p.pair();
        return y ? x : 0;
    }

    function pointer() public returns (uint256) {
        (S storage p, uint256 x) = (s, 1);
        p.a = x;
        return s.a;
    }

    function strings() public view returns (string memory, string memory) {
        (string memory a, string memory b) = (name, "x");
        return (b, a);
    }

    function swap(uint256 x, uint256 y) public pure returns (uint256, uint256) {
        (x, y) = (y, x);
        (x, ) = (x, y);
        return (x, y);
    }
}
