// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Padrões aceitos pela disciplina de efeitos: um efeito com irmãos estáveis, chamadas externas view e curto-circuito.
pragma solidity ^0.8.0;

interface IToken {
    function transfer(address to, uint256 amount) external returns (bool);
    function balanceOf(address who) external view returns (uint256);
}

contract Effects {
    IToken public token;
    uint256 public total;
    mapping(address => uint256) public credit;

    constructor(IToken t) {
        token = t;
    }

    function pay(address to, uint256 amount) public {
        require(token.transfer(to, amount), "transfer failed");
    }

    function accumulate(uint256 amount) public returns (uint256 acc) {
        acc = 1;
        acc += bump(amount);
    }

    function record(address who) public {
        uint256 b = token.balanceOf(who);
        credit[who] = b + credit[who];
    }

    function shortCircuit(bool skip) public returns (bool) {
        return skip || bump(1) > 0;
    }

    function bump(uint256 amount) internal returns (uint256) {
        total += amount;
        return total;
    }
}
