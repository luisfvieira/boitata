// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

contract Timelock {
    event Deposited(address indexed, uint256, uint256);
    event Withdrawn(address indexed, uint256);

    error NotOwner(address);
    error Paused();
    error TooEarly(uint256, uint256);

    address public owner = msg.sender;
    bool public paused;
    bool private locked;
    uint64 public delay;
    mapping(address => uint256) public balances;
    mapping(address => uint256) public unlockAt;
    uint256 public total;
    uint256 public ops;

    modifier onlyOwner {
        if (msg.sender != owner) {
            revert NotOwner(msg.sender);
        }
        _;
    }

    modifier whenNotPaused {
        if (paused) {
            revert Paused();
        }
        _;
    }

    modifier nonReentrant {
        require(!locked, "reentrant");
        locked = true;
        _;
        locked = false;
    }

    modifier counted {
        _;
        ops += 1;
    }

    modifier skipZero(uint256 amount) {
        if (amount == 0) {
            return;
        }
        _;
    }

    modifier changesTotal(uint256 amount, bool up) {
        uint256 before = total;
        _;
        if (up) {
            require(total == before + amount, "total");
        } else {
            require(total + amount == before, "total");
        }
    }

    modifier validDelay(uint64 d) {
        require(d <= 1000000, "delay");
        _;
    }

    constructor(uint64 delay_) validDelay(delay_) {
        delay = delay_;
    }

    function deposit(uint256 amount) external whenNotPaused nonReentrant skipZero(amount) changesTotal(amount, true) counted returns (uint256 unlock) {
        unlock = block.timestamp + uint256(delay);
        balances[msg.sender] += amount;
        unlockAt[msg.sender] = unlock;
        total += amount;
        emit Deposited(msg.sender, amount, unlock);
    }

    function withdraw() external whenNotPaused nonReentrant counted returns (uint256 amount) {
        amount = balances[msg.sender];
        if (amount == 0) {
            return 0;
        }
        if (block.timestamp < unlockAt[msg.sender]) {
            revert TooEarly(block.timestamp, unlockAt[msg.sender]);
        }
        debit(msg.sender, amount);
        emit Withdrawn(msg.sender, amount);
    }

    function debit(address who, uint256 amount) internal changesTotal(amount, false) {
        balances[who] -= amount;
        total -= amount;
    }

    function setPaused(bool p) external onlyOwner {
        paused = p;
    }

    function setDelay(uint64 d) external onlyOwner validDelay(d) {
        delay = d;
    }
}
