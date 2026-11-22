// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// address e address payable: conversões, payable(msg.sender), saldos e comparações.
pragma solidity ^0.8.0;

contract Addresses {
    function zero() public pure returns (address) {
        return address(0);
    }

    function fromUint(uint160 v) public pure returns (address) {
        return address(v);
    }

    function toUint(address a) public pure returns (uint160) {
        return uint160(a);
    }

    function viaBytes(bytes20 b) public pure returns (address, bytes20) {
        address a = address(b);
        return (a, bytes20(a));
    }

    function caller() public view returns (address payable) {
        return payable(msg.sender);
    }

    function balancesOf(address a) public view returns (uint256, uint256) {
        return (a.balance, address(this).balance);
    }

    function order(address a, address payable b) public pure returns (bool, bool) {
        return (a == b, a < b);
    }
}
