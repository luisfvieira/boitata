// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// pure, view, payable e não payable; pure chamando função externa pure; escrita em memory dentro de pure.
pragma solidity ^0.8.0;

interface IPure {
    function calc(uint256 v) external pure returns (uint256);
}

contract Mutability {
    uint256 private stored;

    function double(uint256 v) public pure returns (uint256) {
        return v * 2;
    }

    function readState() public view returns (uint256) {
        return stored + block.number;
    }

    function pay() public payable returns (uint256) {
        stored += msg.value;
        return stored;
    }

    function nonPayable(uint256 x) public {
        stored = x;
    }

    function pureExternal(IPure c, uint256 x) public pure returns (uint256) {
        return c.calc(x);
    }

    function memoryInPure() public pure returns (uint256) {
        uint256[] memory a = new uint256[](1);
        a[0] = 5;
        return a[0];
    }
}
