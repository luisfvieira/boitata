// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Campos de struct chamados balance e length e funções push e pop de interface: o parser lê e.balance, e.length, c.push(...) e c.pop() pela forma, e a elaboração decide pelo tipo de e (ADR 0022).
pragma solidity ^0.8.0;

interface IStack {
    function push(uint256 v) external;
    function pop() external;
}

contract MemberNames {
    struct Account {
        uint256 balance;
        uint256 length;
    }

    Account internal acct;
    uint256[] internal xs;

    function total() public view returns (uint256) {
        return acct.balance + acct.length + address(this).balance + xs.length;
    }

    function set(uint256 b, uint256 l) public {
        acct.balance = b;
        acct.length = l;
    }

    function forward(IStack s) public {
        s.push(1);
        s.pop();
        xs.push(2);
        xs.pop();
    }
}
