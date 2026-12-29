// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Mapeamentos simples e aninhados, getters públicos, nomes de chave e ponteiro de storage para mapeamento.
pragma solidity ^0.8.0;

contract Mappings {
    mapping(address => uint256) public balanceOf;
    mapping(address holder => mapping(address delegate => uint256)) public allowance;
    mapping(uint256 => bool) private used;

    function set(address who, uint256 v) public {
        balanceOf[who] = v;
    }

    function approve(address spender, uint256 v) public {
        allowance[msg.sender][spender] = v;
    }

    function markUsed(uint256 id) public returns (bool firstTime) {
        firstTime = !used[id];
        used[id] = true;
    }

    function viaPointer(address who) public {
        mapping(address => uint256) storage m = balanceOf;
        m[who] += 1;
    }
}
