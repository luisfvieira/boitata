// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Um bug que depende do argumento do construtor (ADR 0040): só uma taxa acima de 100% o mostra. Sem
/// tag NatSpec, a CLI gera o argumento, um novo a cada sequência da campanha.
contract Commission {
    uint16 public immutable feeBps;
    uint256 public volume;
    uint256 public collected;

    constructor(uint16 fee) {
        feeBps = fee; // BUG: falta require(fee <= 10_000)
    }

    function trade(uint128 amount) public {
        volume += amount;
        collected += uint256(amount) * feeBps / 10_000;
    }

    function invariant_feeWithinVolume() public view returns (bool) {
        return collected <= volume;
    }
}
