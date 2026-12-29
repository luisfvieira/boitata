// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-SIMPLE-TARGET
// m[k] = f() com f alterando k: a posição escrita depende da ordem.
pragma solidity ^0.8.0;

contract C {
    mapping(uint256 => uint256) private m;
    uint256 private k;

    function f() internal returns (uint256) {
        k += 1;
        return k;
    }

    function h() public {
        m[k] = f();
    }
}
