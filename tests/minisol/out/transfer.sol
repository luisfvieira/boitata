// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject OUT-ADDRESS-MEMBER
// transfer (obsoleto, com remoção prevista).
pragma solidity ^0.8.0;

contract C {
    function f(address payable a) public {
        a.transfer(1);
    }
}
