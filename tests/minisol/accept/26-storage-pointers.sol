// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Parâmetros storage em função interna, ponteiros locais reapontados e ponteiro para mapeamento.
pragma solidity ^0.8.0;

contract StoragePointers {
    struct Box {
        uint256 value;
    }

    Box private first;
    Box private second;
    mapping(uint256 => uint256) private table;

    function fill(Box storage b, uint256 v) internal {
        b.value = v;
    }

    function setBoth(uint256 v) public {
        fill(first, v);
        fill(second, v + 1);
    }

    function choose(bool useFirst) public view returns (uint256) {
        Box storage b = second;
        if (useFirst) {
            b = first;
        }
        return b.value;
    }

    function writeTable(uint256 k, uint256 v) public {
        mapping(uint256 => uint256) storage t = table;
        t[k] = v;
    }
}
