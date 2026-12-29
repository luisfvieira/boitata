// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Um bug que depende do tempo (F8, ADR 0023): as sequências do motor avançam
/// block.timestamp. Um lance no exato instante do fim é aceito depois da liquidação. A tag NatSpec
/// do construtor dá à CLI (F10, ADR 0025) o argumento dele.
contract Auction {
    uint256 public immutable end;
    bool public settled;
    uint256 public highest;
    address public winner;

    /// @custom:boitata-args 1000
    constructor(uint256 duration) {
        end = block.timestamp + duration;
    }

    function bid(uint256 amount) public {
        require(block.timestamp <= end, "ended"); // BUG: deveria ser <
        assert(!settled);
        if (amount > highest) {
            highest = amount;
            winner = msg.sender;
        }
    }

    function settle() public {
        require(block.timestamp >= end, "too early");
        settled = true;
    }
}
