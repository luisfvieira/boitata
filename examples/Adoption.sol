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

/// Contrato de teste (F11b): `boitata test examples/Adoption.sol` confere o invariante depois de
/// cada passo.
contract AdoptionTest {
    Adoption public immutable adoption;

    constructor(Adoption a) {
        adoption = a;
    }

    /// getAdopters devolve o mesmo que o getter de cada posição.
    function invariant_gettersAgree() public view returns (bool) {
        address[16] memory all = adoption.getAdopters();
        uint256 i = 0;
        while (i < 16) {
            if (all[i] != adoption.adopters(i)) {
                return false;
            }
            i += 1;
        }
        return true;
    }
}
