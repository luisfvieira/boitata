// SPDX-License-Identifier: Apache-2.0
// solc: error address is not implicitly convertible to expected type (type of first return variable) bytes20
// minisol: reject type
// Um hexadecimal de 40 dígitos tem tipo address, mesmo com o checksum certo: bytes20 não tem
// literal hexadecimal (T-Hex); a EDSL escreve bytes20(uint160(z)).
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (bytes20) {
        return 0x0000000000000000000000000000000000000001;
    }
}
