// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// string opaca: estado, parâmetro, evento, retorno, mensagem de revert, escapes e literal unicode.
pragma solidity ^0.8.0;

contract Strings {
    string public greeting = "hello";

    event Greeted(string text);

    function set(string memory text) public {
        greeting = text;
        emit Greeted(text);
    }

    function get() public view returns (string memory) {
        return greeting;
    }

    function escaped() public pure returns (string memory) {
        return "a\nb\"c";
    }

    function failWith(string memory reason) public pure {
        revert(reason);
    }

    function accented() public pure returns (string memory) {
        return unicode"ação";
    }
}
