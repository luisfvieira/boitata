// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.27;

/// Laços `for` e `do`-`while` com `continue`, `break` e `return`, lidos pelo parser da F7
/// (ADR 0022), que os reescreve em `while`. A versão reescrita, impressa pelo pretty-printer, é
/// `LoopsWhile.sol` (gerado por `cabal test solpbt-syntax`); `Loops.t.sol` confere que as duas
/// executam igual nos dois geradores.
contract Loops {
    function sumSkip(uint256 n) external pure returns (uint256 s) {
        for (uint256 i = 1; i <= n; i++) {
            if (i % 3 == 0) continue;
            s += i;
        }
    }

    function evenSquares(uint256 n, uint256 limit) external pure returns (uint256 s) {
        for (uint256 i = 0; i < n; i++) {
            if (i % 2 == 1) continue;
            if (i * i > limit) break;
            s += i;
        }
    }

    function doOdd(uint256 n) external pure returns (uint256 s) {
        uint256 i = 0;
        do {
            i++;
            if (i % 2 == 0) continue;
            s += i;
        } while (i < n);
    }

    function doBreak(uint256 n) external pure returns (uint256 s) {
        uint256 i = 0;
        do {
            i++;
            if (i == 7) break;
            if (i % 3 == 0) continue;
            s += i;
        } while (i < n);
    }

    function nested(uint256 n) external pure returns (uint256 s) {
        for (uint256 i = 0; i < n; i++) {
            for (uint256 j = 0; j < n; j++) {
                if (j > i) break;
                if ((i + j) % 2 == 1) continue;
                s += i * j;
            }
            if (s > 100) break;
        }
    }

    function returnInside(uint256 n) external pure returns (uint256) {
        for (uint256 i = 0; i < n; i++) {
            if (i % 2 == 0) continue;
            if (i > 4) return i * 10;
        }
        return 1;
    }

    function checkedPost(uint8 start) external pure returns (uint256 s) {
        for (uint8 i = start; i >= start; i++) {
            if (i % 2 == 0) continue;
            s += i;
        }
    }

    function noHeader() external pure returns (uint256 k) {
        for (;;) {
            k += 1;
            if (k == 5) break;
        }
    }
}
