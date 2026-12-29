// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// string (F13a, ADR 0031): campos e arrays de string, chave string, string em memória, literal em
// bytesM (implícito, explícito e à direita de uma comparação), constante, mensagens vindas de
// variáveis, catch Error com nome, eventos e erros com string (indexed) e chamadas externas.
pragma solidity ^0.8.0;

interface INamed {
    function name() external view returns (string memory);
    function rename(string memory n) external;
}

contract Named {
    string internal current = unicode"nome é";

    function name() external view returns (string memory) {
        return current;
    }

    function rename(string memory n) external {
        require(bytes4("ok") != 0, n);
        current = n;
    }
}

contract Strings {
    struct Item {
        string label;
        uint256 qty;
    }

    string public constant PREFIX = "item:";
    Item[] public items;
    string[] public tags;
    mapping(string => uint256) public byLabel;
    mapping(address => string) public notes;
    bytes4 public code = "ab";
    string public lastError;

    event Added(string indexed label, string note, uint256 qty);
    error Missing(string label);

    function add(string memory label, uint256 qty) public {
        items.push(Item(label, qty));
        tags.push(label);
        byLabel[label] = qty;
        notes[msg.sender] = label;
        emit Added(label, PREFIX, qty);
    }

    function copy(uint256 i) public view returns (string memory) {
        Item memory it = items[i];
        string memory s = it.label;
        return s;
    }

    function swapFirst(string memory label) public {
        Item storage first = items[0];
        first.label = label;
        tags[0] = first.label;
        delete tags[1];
        tags.pop();
    }

    function find(string memory label) public view returns (uint256) {
        if (byLabel[label] == 0) revert Missing(label);
        return byLabel[label];
    }

    function bytesOf() public pure returns (bytes4) {
        return bytes4("abcd");
    }

    function same(bytes2 b) public pure returns (bool) {
        bytes2 h = "hi";
        return b == "hi" && h == b;
    }

    function relay(INamed target, string memory n) public returns (string memory) {
        target.rename(n);
        return target.name();
    }

    function tryRename(INamed target, string memory n) public {
        try target.rename(n) {
            lastError = "";
        } catch Error(string memory reason) {
            lastError = reason;
        }
    }

    function mustDiffer(uint256 a, uint256 b, string memory why) public pure {
        if (a == b) revert(why);
    }
}
