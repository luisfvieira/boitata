// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Chamadas externas de alto nível no fragmento formalizado (ADR 0018): interface, tipo de
// contrato em variável de estado e parâmetro, this, conversões, comparação, chamada com valor,
// getter como função externa e chamada estática. Elaborado em hs/solpbt-core/test.
pragma solidity ^0.8.0;

interface ICounter {
    function increment() external;
    function deposit() external payable;
    function count() external view returns (uint256);
}

contract Counter {
    uint256 public count;
    uint256 public received;

    function increment() external {
        count += 1;
    }

    function deposit() external payable {
        received += msg.value;
    }

    function self() external view returns (Counter) {
        return this;
    }
}

contract Caller {
    ICounter public target;

    constructor(ICounter t) {
        target = t;
    }

    function bump() public returns (uint256) {
        target.increment();
        return target.count();
    }

    function fund() public payable {
        target.deposit{value: msg.value}();
    }

    function asContract(address a) public view returns (uint256) {
        return ICounter(a).count();
    }

    function asAddress() public view returns (address) {
        return address(target);
    }

    function same(ICounter a) public view returns (bool) {
        return a == target;
    }
}
