// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-INDEXED-REF
// Argumento indexed de tipo referência com um irmão que tem efeito: o legado calcula o hash antes de bump, o via-IR depois.
pragma solidity ^0.8.0;

contract C {
    event E(uint64[] indexed xs, uint256 r);

    function bump(uint64[] memory a) internal pure returns (uint256) {
        a[0] = 9;
        return 1;
    }

    function f() public {
        uint64[] memory a = new uint64[](1);
        emit E(a, bump(a));
    }
}
