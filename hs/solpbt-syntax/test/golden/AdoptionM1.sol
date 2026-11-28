// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

contract AdoptionM1 {
    mapping(uint256 => address) public adopters;

    function adopt(uint256 petId) public returns (uint256 id) {
        require(petId <= 15, "invalid pet");
        adopters[petId] = msg.sender;
        return petId;
    }
}
