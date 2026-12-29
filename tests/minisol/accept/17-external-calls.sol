// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Chamadas externas via interface (com valor), getter público como função externa, receive e fallback.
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

    receive() external payable {
        received += msg.value;
    }

    fallback() external payable {
        count += 100;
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
}
