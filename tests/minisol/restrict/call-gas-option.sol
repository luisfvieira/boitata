// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-CALL
// Opção gas em chamada de baixo nível.
pragma solidity ^0.8.0;

contract C {
    function f(address a) public {
        (bool ok, ) = a.call{value: 1, gas: 5000}("");
        require(ok);
    }
}
