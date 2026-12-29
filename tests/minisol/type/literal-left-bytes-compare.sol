// SPDX-License-Identifier: Apache-2.0
// solc: error Built-in binary operator == cannot be applied to types int_const 0 and bytes4
// minisol: reject type
// Também nas comparações e com o literal 0 (que converte para qualquer bytesM): b == 0 é
// aceito, 0 == b não.
pragma solidity ^0.8.0;

contract C {
    function f(bytes4 b) public pure returns (bool) {
        return 0 == b;
    }
}
