// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

contract FeeVault {
    uint16 public constant BPS = 10000;
    uint16 constant MAX_FEE = uint16(BPS) / 20;
    uint64 constant CAP = uint64(2) ** 40;
    uint64 constant MIN_DEPOSIT = uint64(CAP) >> 30;

    event Deposited(address indexed, uint64, uint64);

    error FeeTooHigh(uint16, uint16);
    error BelowMinimum(uint64);
    error OverCap(uint64, uint64);

    address public immutable owner;
    uint16 public immutable fee;
    uint64 public immutable cap;
    uint256 public immutable deployedAt = block.timestamp;
    mapping(address => uint64) public balances;
    uint64 public collected;
    uint64 public total;

    constructor(uint16 fee_, uint64 cap_) {
        if (fee_ > MAX_FEE) {
            revert FeeTooHigh(fee_, MAX_FEE);
        }
        owner = msg.sender;
        fee = fee_;
        cap = CAP;
        if (cap_ != 0 && cap_ < CAP) {
            cap = cap_;
        }
    }

    function quote(uint64 amount) public view returns (uint64 r) {
        return uint64(uint256(amount) * uint256(fee) / uint256(BPS));
    }

    function deposit(uint64 amount) public {
        if (amount < MIN_DEPOSIT) {
            revert BelowMinimum(amount);
        }
        uint64 f = quote(amount);
        if (total + amount > cap) {
            revert OverCap(total + amount, cap);
        }
        balances[msg.sender] += amount - f;
        collected += f;
        total += amount;
        emit Deposited(msg.sender, amount - f, f);
    }

    function withdrawFees() public returns (uint64 amount) {
        require(msg.sender == owner, "not owner");
        amount = collected;
        collected = 0;
    }

    function wrapped() public pure returns (uint16 r) {
        unchecked {
            return uint16(BPS) * 7;
        }
    }
}
