// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Ether e payable: construtor e função payable, msg.value em inicializador, em função
// interna view e em modificador de função payable; address payable em variável, array,
// comparação, condicional e payable(0); saldos de address(this) e de outra conta.
pragma solidity ^0.8.0;

contract Ether {
    address payable public owner = payable(msg.sender);
    address payable[] public payees;
    uint256 public total;

    modifier paid() {
        require(msg.value > 0);
        _;
    }

    constructor() payable {
        total = msg.value;
    }

    function deposit() external payable paid {
        total += msg.value;
        payees.push(payable(msg.sender));
    }

    function seen() internal view returns (uint256) {
        return msg.value;
    }

    function both(address payable a, address b) public pure returns (bool) {
        return a == b || address(a) == payable(b);
    }

    function zero() public pure returns (address payable) {
        return payable(0);
    }

    function funds() external view returns (uint256) {
        return address(this).balance + owner.balance;
    }

    function pick(bool c, address b) external view returns (address) {
        return c ? owner : b;
    }
}
