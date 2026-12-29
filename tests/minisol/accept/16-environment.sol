// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// msg.sender, msg.value (em payable e em função interna), block.*, this e unidades de tempo.
pragma solidity ^0.8.0;

contract Environment {
    function context() public view returns (address, uint256, uint256, uint256) {
        return (msg.sender, block.timestamp, block.number, block.prevrandao);
    }

    function paid() public payable returns (uint256) {
        return msg.value;
    }

    function internalValue() internal view returns (uint256) {
        return msg.value;
    }

    function forward() public payable returns (uint256) {
        return internalValue();
    }

    function self() public view returns (address, uint256) {
        return (address(this), address(this).balance);
    }

    function expired(uint256 start) public view returns (bool) {
        return block.timestamp >= start + 2 days;
    }
}
