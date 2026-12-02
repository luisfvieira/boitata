// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

contract Crowdfund {
    uint256 public constant MIN = 10;

    event Contributed(address indexed, uint256, uint256);

    error Closed(uint256, uint256);
    error TooSmall(uint256, uint256);

    address payable public immutable beneficiary;
    uint256 public immutable goal;
    uint256 public immutable deadline;
    uint256 public seed;
    uint256 public raised;
    mapping(address => uint256) public contributions;

    modifier open {
        if (block.timestamp >= deadline) {
            revert Closed(block.timestamp, deadline);
        }
        _;
    }

    constructor(address payable beneficiary_, uint256 goal_, uint256 duration) payable {
        beneficiary = beneficiary_;
        goal = goal_;
        deadline = block.timestamp + duration;
        seed = msg.value;
    }

    function contribute() external payable open returns (uint256 r) {
        if (msg.value < MIN) {
            revert TooSmall(msg.value, MIN);
        }
        credit(msg.sender);
        return raised;
    }

    function contributeFor(address who) external payable open {
        if (msg.value < MIN) {
            revert TooSmall(msg.value, MIN);
        }
        credit(who);
    }

    function credit(address who) internal {
        contributions[who] += msg.value;
        raised += msg.value;
        emit Contributed(who, msg.value, raised);
    }

    function reached() public view returns (bool r) {
        return raised >= goal;
    }

    function held() external view returns (uint256 r) {
        return address(this).balance;
    }

    function balanceOf(address a) external view returns (uint256 r) {
        return a.balance;
    }

    function isBeneficiary(address a) external view returns (bool r) {
        return a == address(beneficiary);
    }

    function payee() external view returns (address payable r) {
        return payable(msg.sender);
    }

    function status() external view returns (uint256 r) {
        if (reached()) {
            return 2;
        }
        return block.timestamp < deadline ? uint256(1) : uint256(0);
    }
}
