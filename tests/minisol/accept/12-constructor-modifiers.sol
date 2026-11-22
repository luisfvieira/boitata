// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Construtor payable com modificador; modificadores com parâmetros, sem parênteses, com return; e uso de msg.value.
pragma solidity ^0.8.0;

contract ConstructorModifiers {
    address public owner;
    uint256 public deposits;
    bool private locked;

    modifier onlyOwner() {
        require(msg.sender == owner, "not owner");
        _;
    }

    modifier atLeast(uint256 amount, uint256 minimum) {
        require(amount >= minimum, "too small");
        _;
    }

    modifier noReentry {
        require(!locked, "locked");
        locked = true;
        _;
        locked = false;
    }

    modifier paid() {
        require(msg.value > 0, "no value");
        _;
    }

    modifier skipWhenZero(uint256 amount) {
        if (amount == 0) return;
        _;
    }

    constructor() payable paid {
        owner = msg.sender;
        deposits = msg.value;
    }

    function setOwner(address next) public onlyOwner {
        owner = next;
    }

    function deposit() public payable paid noReentry {
        deposits += msg.value;
    }

    function bounded(uint256 v) public view atLeast(v, 3) returns (uint256) {
        return v + deposits;
    }

    function maybe(uint256 v) public skipWhenZero(v) {
        deposits += v;
    }
}
