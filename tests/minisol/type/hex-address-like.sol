// SPDX-License-Identifier: Apache-2.0
// solc: error This looks like an address but is not exactly 40 hex digits
// minisol: reject type
// Um hexadecimal de 39 a 41 dígitos é um literal de endereço (R-ADDRESS-LITERAL; T-Hex).
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (uint256) {
        return 0x00000000000000000000000000000000000000001;
    }
}
