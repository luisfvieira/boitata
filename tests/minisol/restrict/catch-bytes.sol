// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: reject R-CATCH-BYTES
// catch (bytes memory ...).
pragma solidity ^0.8.0;

interface I {
    function g() external;
}

contract C {
    uint256 public failures;

    function f(I i) public {
        try i.g() {
        } catch (bytes memory) {
            failures += 1;
        }
    }
}
