// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: reject R-STORAGE-RETURN
// Retorno com localização storage.
pragma solidity ^0.8.0;

contract C {
    struct Box {
        uint256 value;
    }

    Box private first;

    function g() internal view returns (Box storage) {
        return first;
    }
}
