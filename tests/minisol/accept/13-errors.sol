// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// require, revert e assert com e sem mensagem; erros customizados de contrato e de arquivo; require com erro customizado.
pragma solidity ^0.8.27;

error Unauthorized(address caller);

contract Errors {
    error TooLarge(uint256 value, uint256 limit);

    uint256 public constant MAX = 100;

    function req(uint256 v) public pure returns (uint256) {
        require(v <= MAX);
        return v;
    }

    function reqMessage(uint256 v) public pure returns (uint256) {
        require(v <= MAX, "too large");
        return v;
    }

    function reqCustom(uint256 v) public pure returns (uint256) {
        require(v <= MAX, TooLarge(v, MAX));
        return v;
    }

    function rev(uint256 v) public pure {
        if (v > MAX) revert TooLarge(v, MAX);
    }

    function revMessage() public pure {
        revert("always");
    }

    function revEmpty() public pure {
        revert();
    }

    function fileLevel() public view {
        if (msg.sender != address(0)) revert Unauthorized(msg.sender);
    }

    function check(uint256 v) public pure {
        assert(v != 7);
    }

    function messageVar(string memory why) public pure {
        require(false, why);
    }
}
