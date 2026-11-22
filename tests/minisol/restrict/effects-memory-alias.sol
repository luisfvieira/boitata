// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-EFFECTS
// Função pure com parâmetro em memory tem efeito: bump(p) altera p.x, lido pelo irmão.
pragma solidity ^0.8.0;

contract C {
    struct P {
        uint256 x;
    }

    function bump(P memory p) internal pure returns (uint256) {
        p.x += 1;
        return p.x;
    }

    function h() public pure returns (uint256) {
        P memory p = P(1);
        return bump(p) + p.x;
    }
}
