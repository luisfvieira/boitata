// SPDX-License-Identifier: Apache-2.0
// solc: error Different number of components on the left hand side (2) than on the right hand side (3)
// minisol: reject type
// O número de componentes dos dois lados é o mesmo.
pragma solidity ^0.8.0;

contract C {
    function f() public pure returns (uint256) {
        (uint256 a, ) = (1, 2, 3);
        return a;
    }
}
