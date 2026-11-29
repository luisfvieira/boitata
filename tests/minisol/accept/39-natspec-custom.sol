// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Tags NatSpec próprias da CLI (F10, ADR 0025): o solc aceita @custom:<nome> (letras minúsculas e
// "-") num contrato, num construtor e numa função, também repetidas e em comentários /** */, e as
// copia para o devdoc. Uma tag sem "custom:" (@solpbt-args) é um erro do solc. O MiniSol descarta
// os comentários; a CLI lê @custom:solpbt-args e @custom:solpbt-value no construtor e
// @custom:solpbt-skip no contrato. Uma função invariant_* sem retorno (como no Foundry) é um
// invariante que só falha revertendo.
pragma solidity ^0.8.0;

/// @title Ajudante
/// @custom:solpbt-skip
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
     * @custom:solpbt-args 1000, actor2
     * @custom:solpbt-value 3 wei
     */
    constructor(uint256 c, address o) payable {
        cap = c;
        owner = o;
    }

    /// @custom:solpbt-note uma tag desconhecida também é aceita pelo solc
    /// @custom:solpbt-note repetida
    function poke() public {}

    function invariant_capPositive() public view {
        require(cap > 0);
    }
}
