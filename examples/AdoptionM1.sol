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

/// Contrato de teste (F11b): `boitata test examples/AdoptionM1.sol` confere o invariante depois
/// de cada passo.
contract AdoptionM1Test {
    AdoptionM1 public immutable adoption;

    constructor(AdoptionM1 a) {
        adoption = a;
    }

    /// Só os animais de 0 a 15 são adotados.
    function invariant_onlyValidPets() public view returns (bool) {
        return adoption.adopters(16) == address(0) && adoption.adopters(255) == address(0);
    }
}
