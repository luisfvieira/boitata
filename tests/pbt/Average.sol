// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Propriedades com argumentos em Solidity (F8, ADR 0023): o motor chama property_* com
/// argumentos gerados, e ela precisa devolver true (um revert descarta o caso).
contract Average {
    /// BUG: arredonda as duas metades para baixo; a média de 1 e 1 dá 0.
    function average(uint256 a, uint256 b) public pure returns (uint256) {
        return a / 2 + b / 2;
    }

    /// A média fica entre os dois valores.
    function property_averageBetween(uint256 a, uint256 b) public pure returns (bool) {
        uint256 m = average(a, b);
        uint256 lo = a < b ? a : b;
        uint256 hi = a < b ? b : a;
        return lo <= m && m <= hi;
    }
}
