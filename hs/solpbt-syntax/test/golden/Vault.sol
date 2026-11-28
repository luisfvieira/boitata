// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

interface IReceiver {
    function onWithdraw(uint256 amount) external payable;
}

contract Vault {
    event Withdrawn(address indexed, uint256);

    error Insufficient(uint256, uint256);

    mapping(address => uint256) public balances;
    uint256 public totalDeposits;

    function deposit() external payable {
        balances[msg.sender] += msg.value;
        totalDeposits += msg.value;
    }

    function withdraw(uint256 amount) external {
        uint256 b = balances[msg.sender];
        if (b < amount) {
            revert Insufficient(b, amount);
        }
        balances[msg.sender] = b - amount;
        totalDeposits -= amount;
        IReceiver(msg.sender).onWithdraw{value: amount}(amount);
        emit Withdrawn(msg.sender, amount);
    }

    function held() external view returns (uint256 r) {
        return address(this).balance;
    }
}

contract Saver {
    Vault public immutable vault;
    uint256 public received;

    constructor(Vault v) {
        vault = v;
    }

    function save() external payable {
        vault.deposit{value: msg.value}();
    }

    function take(uint256 amount) external {
        vault.withdraw(amount);
    }

    function onWithdraw(uint256 amount) external payable {
        received += msg.value;
    }

    function saved() external view returns (uint256 r) {
        return vault.balances(address(this));
    }

    function savedViaThis() external view returns (uint256 r) {
        return this.saved();
    }
}

contract Attacker {
    Vault public immutable vault;
    uint256 public reentries;
    uint256 public stolen;

    constructor(Vault v) {
        vault = v;
    }

    function attack() external payable {
        vault.deposit{value: msg.value}();
        vault.withdraw(msg.value);
    }

    function onWithdraw(uint256 amount) external payable {
        stolen += msg.value;
        if (reentries == 0) {
            reentries += 1;
            vault.withdraw(amount);
        }
    }
}
