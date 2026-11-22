// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject OUT-IMPORT
// import (o MiniSol trabalha com um único arquivo).
pragma solidity ^0.8.0;

import "./inheritance.sol";

contract C {
    function f(A a) public view returns (uint256) {
        return a.x();
    }
}
