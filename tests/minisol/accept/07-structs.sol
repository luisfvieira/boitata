// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Structs em storage (com mapeamento), ponteiros, construtor posicional e nomeado, cópia e compartilhamento em memory.
pragma solidity ^0.8.0;

contract Structs {
    struct Account {
        uint256 balance;
        bool active;
        mapping(uint256 => bool) flags;
    }

    struct Point {
        uint256 x;
        uint256 y;
    }

    mapping(address => Account) private accounts;
    Point public origin;
    Point[] public path;

    function open() public {
        Account storage acc = accounts[msg.sender];
        acc.active = true;
        acc.flags[1] = true;
    }

    function deposit(uint256 v) public {
        accounts[msg.sender].balance += v;
    }

    function balanceOf(address who) public view returns (uint256) {
        return accounts[who].balance;
    }

    function setOrigin(uint256 px, uint256 py) public {
        origin = Point(px, py);
    }

    function named() public pure returns (uint256) {
        Point memory p = Point({y: 2, x: 1});
        return p.x + p.y;
    }

    function copy() public view returns (uint256) {
        Point memory p = origin;
        return p.x;
    }

    function aliasing() public pure returns (uint256) {
        Point memory p = Point(1, 2);
        Point memory q = p;
        q.x = 10;
        return p.x;
    }

    function addPoint(uint256 px) public {
        path.push(Point(px, 0));
    }
}
