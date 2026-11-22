// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-FALLBACK-ARGS
// fallback com parâmetro e retorno.
pragma solidity ^0.8.0;

contract C {
    fallback(bytes calldata input) external returns (bytes memory) {
        return input;
    }
}
