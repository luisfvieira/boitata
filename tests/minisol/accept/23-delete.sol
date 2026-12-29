// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// delete em variável de estado, elemento de array, struct com mapeamento, local e array em memory.
pragma solidity ^0.8.0;

contract Delete {
    struct Entry {
        uint256 amount;
        mapping(address => bool) seen;
    }

    uint256 public total = 5;
    uint256[] public list;
    Entry private entry;

    function resetTotal() public {
        delete total;
    }

    function clearItem(uint256 i) public {
        delete list[i];
    }

    function clearEntry() public {
        delete entry;
    }

    function local() public pure returns (uint256) {
        uint256 a = 3;
        delete a;
        return a;
    }

    function memoryArray() public pure returns (uint256) {
        uint256[] memory a = new uint256[](2);
        a[0] = 1;
        delete a;
        return a.length;
    }
}
