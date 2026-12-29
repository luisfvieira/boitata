// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-CALL
// Resultado bytes da chamada de baixo nível usado.
pragma solidity ^0.8.0;

contract C {
    function f(address a) public returns (uint256) {
        (bool ok, bytes memory d) = a.call{value: 1}("");
        require(ok);
        return d.length;
    }
}
