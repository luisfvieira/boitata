// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Tags NatSpec próprias da CLI (F10, ADR 0025): o solc aceita @custom:<nome> (letras minúsculas e
// "-") num contrato, num construtor e numa função, também repetidas e em comentários /** */, e as
// copia para o devdoc. Uma tag sem "custom:" (@boitata-args) é um erro do solc. O MiniSol descarta
// os comentários; a CLI lê @custom:boitata-args e @custom:boitata-value no construtor e
// @custom:boitata-skip no contrato. Uma função invariant_* sem retorno (como no Foundry) é um
// invariante que só falha revertendo.
pragma solidity ^0.8.0;

/// @title Ajudante
/// @custom:boitata-skip
contract Helper {
    function one() public pure returns (uint256) {
        return 1;
    }
}

contract Holder {
    uint256 public immutable cap;
    address public immutable owner;

    /**
     * @notice Implantado pela CLI com estes argumentos e valor.
     * @custom:boitata-args 1000, actor2
     * @custom:boitata-value 3 wei
     */
    constructor(uint256 c, address o) payable {
        cap = c;
        owner = o;
    }

    /// @custom:boitata-note uma tag desconhecida também é aceita pelo solc
    /// @custom:boitata-note repetida
    function poke() public {}

    function invariant_capPositive() public view {
        require(cap > 0);
    }
}
