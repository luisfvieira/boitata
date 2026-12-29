// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Literais: unidades, frações com unidade, notação científica, separadores, hexadecimais e expressões literais exatas.
pragma solidity ^0.8.0;

contract Literals {
    uint256 public constant ONE_AND_HALF = 1.5 ether;
    uint256 public constant WEEK = 1 weeks;
    uint256 public constant BIG = 2**256 - 1;
    uint256 public constant SCI = 2.5e3;
    uint256 public constant SEPARATED = 1_000_000;
    uint256 public constant HEX = 0xff;
    bytes2 public constant PAIR = 0x1234;

    function units() public pure returns (uint256, uint256, uint256) {
        return (1 wei, 1 gwei, 1 hours + 30 minutes);
    }

    function folded() public pure returns (int256) {
        return -7 % 3 + (2 ** 10) / 4;
    }
}
