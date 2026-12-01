// SPDX-License-Identifier: UNLICENSED
// solc: error Invalid rational number
// minisol: reject type
// Um componente omitido tem o tipo móvel, e um literal grande demais não tem.
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (uint256 a) {
        (a, ) = (1, 2 ** 300);
    }
}
