// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-ADDRESS-LITERAL
// Literal de endereço com checksum.
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (address) {
        return 0x5B38Da6a701c568545dCfcB03FcB875f56beddC4;
    }
}
