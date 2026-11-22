// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// for, while, do-while, break e continue.
pragma solidity ^0.8.0;

contract Loops {
    function sumFor(uint256 n) public pure returns (uint256 s) {
        for (uint256 i = 1; i <= n; i++) {
            if (i % 3 == 0) continue;
            s += i;
        }
    }

    function sumWhile(uint256 n) public pure returns (uint256 s) {
        uint256 i = 0;
        while (true) {
            if (i >= n) break;
            s += i;
            i += 1;
        }
    }

    function atLeastOnce(uint256 n) public pure returns (uint256 count) {
        do {
            count++;
        } while (count < n);
    }

    function emptyHeader() public pure returns (uint256 k) {
        for (;;) {
            k += 1;
            if (k == 5) break;
        }
    }
}
