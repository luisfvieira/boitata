// SPDX-License-Identifier: Apache-2.0
// solc: error Contains invalid UTF-8 sequence
// minisol: reject type
// Um literal com bytes que não formam UTF-8 válido (\xNN) não converte para string; para bytesM, sim.
pragma solidity ^0.8.0;

contract C {
    bytes2 public b = "\xff\x00";

    function f() public pure returns (string memory) {
        return "\xe0\x80\x80";
    }
}
