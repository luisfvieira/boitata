// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Variáveis de estado com inicializadores, constant (inclusive string) e immutable atribuída em desvios do construtor.
pragma solidity ^0.8.0;

contract StateVariables {
    uint256 public constant LIMIT = 10 ** 6;
    uint256 internal constant DOUBLE = LIMIT * 2;
    string public constant NAME = "state";
    address public immutable owner;
    uint256 public immutable createdAt = block.timestamp;
    uint256 private counter = 1;
    uint256 public derived = counter + 1;

    constructor(bool useSender, address other) {
        if (useSender) {
            owner = msg.sender;
        } else {
            owner = other;
        }
    }

    function limits() public pure returns (uint256, uint256) {
        return (LIMIT, DOUBLE);
    }

    function next() public returns (uint256) {
        counter += 1;
        return counter;
    }
}
