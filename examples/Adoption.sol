// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Adoção de animais (exemplo do tutorial "Pet Shop" do Truffle, usado na monografia original).
/// Escrito no subconjunto MiniSol.
contract Adoption {
    address[16] public adopters;

    function adopt(uint256 petId) public returns (uint256) {
        require(petId <= 15, "invalid pet");
        adopters[petId] = msg.sender;
        return petId;
    }

    function getAdopters() public view returns (address[16] memory) {
        return adopters;
    }
}
