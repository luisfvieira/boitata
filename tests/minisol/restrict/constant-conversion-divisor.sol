// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-CONST-EVAL
// O solc não avalia uma constante cujo inicializador tem conversão explícita; o MiniSol avalia, e o divisor é zero.
pragma solidity ^0.8.0;

contract C {
    uint256 constant Z = uint256(0);

    function f() public pure returns (uint256) {
        return 1 / Z;
    }
}
