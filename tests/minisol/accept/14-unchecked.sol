// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Blocos unchecked com wrap; incremento unchecked de contador de laço.
pragma solidity ^0.8.0;

contract Unchecked {
    function wrapAdd(uint8 a, uint8 b) public pure returns (uint8) {
        unchecked {
            return a + b;
        }
    }

    function wrapSub(uint256 a) public pure returns (uint256 r) {
        unchecked {
            r = a - 1;
        }
    }

    function sumBelow(uint256 n) public pure returns (uint256 total) {
        for (uint256 i = 0; i < n; ) {
            total += i;
            unchecked {
                i++;
            }
        }
    }
}
