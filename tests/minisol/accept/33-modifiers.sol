// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Modificadores: argumentos que leem parâmetros e retornos, mesmos nomes no modificador e na
// função, parâmetros em memory e storage, _ num desvio, return no modificador, modificador
// aplicado duas vezes, numa função interna e no construtor, e modificador não usado.
pragma solidity ^0.8.0;

contract Modifiers {
    struct S {
        uint256 x;
    }

    S internal rec;
    uint256 public count;

    modifier bump(uint256 by) {
        uint256 before = count;
        count = before + by;
        _;
    }

    modifier onlyIf(bool c) {
        if (c) {
            _;
        }
    }

    modifier skipZero(uint256 a) {
        if (a == 0) return;
        _;
    }

    modifier touch(S storage p, uint256[] memory xs) {
        p.x = xs.length;
        _;
    }

    modifier unused(uint256 a) {
        require(a > count, "unused");
        _;
    }

    constructor() bump(2) {}

    function f(uint256 a) public bump(a) bump(r) skipZero(a) returns (uint256 r) {
        uint256 before = a;
        r = before + count;
    }

    function g(uint256[] memory xs) public touch(rec, xs) onlyIf(xs.length > 1) returns (uint256) {
        return helper(xs.length);
    }

    function helper(uint256 n) internal bump(n) returns (uint256) {
        return count;
    }
}
