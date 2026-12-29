// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Enums: membros, conversões de e para inteiros sem sinal, type(E).min/max e comparação.
pragma solidity ^0.8.0;

contract Enums {
    enum Status { Pending, Active, Closed }

    Status public status;

    function activate() public {
        status = Status.Active;
    }

    function fromUint(uint256 v) public pure returns (Status) {
        return Status(v);
    }

    function toUint(Status s) public pure returns (uint8, uint256) {
        return (uint8(s), uint256(s));
    }

    function bounds() public pure returns (Status, Status) {
        return (type(Status).min, type(Status).max);
    }

    function isLater(Status a, Status b) public pure returns (bool) {
        return a > b;
    }
}
