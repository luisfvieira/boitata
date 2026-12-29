// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Arrays em storage (push/pop/length) e em memory (new, fixos, aninhados, cópia de storage).
pragma solidity ^0.8.0;

contract Arrays {
    uint256[] public items;
    uint256[3] public fixedItems;

    function add(uint256 v) public {
        items.push(v);
    }

    function addEmpty() public {
        items.push();
    }

    function removeLast() public {
        items.pop();
    }

    function count() public view returns (uint256) {
        return items.length;
    }

    function setFixed(uint256 i, uint256 v) public {
        fixedItems[i] = v;
    }

    function squares(uint256 n) public pure returns (uint256[] memory) {
        uint256[] memory a = new uint256[](n);
        for (uint256 i = 0; i < a.length; i++) {
            a[i] = i * i;
        }
        return a;
    }

    function fixedMemory() public pure returns (uint256[3] memory) {
        uint256[3] memory a;
        a[2] = 7;
        return a;
    }

    function nested(uint256 n) public pure returns (uint256) {
        uint256[][] memory m = new uint256[][](n);
        m[0] = new uint256[](1);
        return m.length;
    }

    function copyToMemory() public view returns (uint256[] memory) {
        uint256[] memory c = items;
        return c;
    }
}
