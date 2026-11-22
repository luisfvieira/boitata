// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-PAYABLE-CONTRACT
// payable(c) com c contrato que tem receive.
pragma solidity ^0.8.0;

contract D {
    receive() external payable {}
}

contract C {
    function f(D d) public pure returns (address payable) {
        return payable(d);
    }
}
