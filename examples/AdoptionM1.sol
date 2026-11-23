// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Adoption reduzido ao fragmento do marco M1 (ADR 0006): o array fixo
/// address[16] vira um mapeamento, e getAdopters (que devolve array em memory)
/// fica de fora.
contract AdoptionM1 {
    mapping(uint256 => address) public adopters;

    function adopt(uint256 petId) public returns (uint256 id) {
        require(petId <= 15, "invalid pet");
        adopters[petId] = msg.sender;
        return petId;
    }
}
