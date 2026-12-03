// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

contract CoinFlip {
    bytes32 public constant DOMAIN = keccak256(abi.encode(uint256(1)));

    event Committed(address indexed, bytes32);
    event Revealed(address indexed, uint256);

    error NotPlayer(address);
    error BadReveal(address);
    error Pending();

    address public immutable alice;
    address public immutable bob;
    mapping(address => bytes32) public commitments;
    mapping(address => uint256) public secrets;
    mapping(address => bool) public revealed;

    modifier onlyPlayer {
        if (msg.sender != alice && msg.sender != bob) {
            revert NotPlayer(msg.sender);
        }
        _;
    }

    constructor(address a, address b) {
        alice = a;
        bob = b;
    }

    function commitmentOf(uint256 secret, bytes32 salt, address who) public pure returns (bytes32 r) {
        return keccak256(abi.encodePacked(DOMAIN, secret, salt, who));
    }

    function commit(bytes32 c) external onlyPlayer {
        require(commitments[msg.sender] == bytes32(uint256(0)), "already committed");
        commitments[msg.sender] = c;
        emit Committed(msg.sender, c);
    }

    function reveal(uint256 secret, bytes32 salt) external onlyPlayer {
        if (commitmentOf(secret, salt, msg.sender) != commitments[msg.sender]) {
            revert BadReveal(msg.sender);
        }
        require(!revealed[msg.sender], "already revealed");
        secrets[msg.sender] = secret;
        revealed[msg.sender] = true;
        emit Revealed(msg.sender, secret);
    }

    function winner() external view returns (address r) {
        if (!revealed[alice] || !revealed[bob]) {
            revert Pending();
        }
        uint256 bit = uint256(keccak256(abi.encode(secrets[alice], secrets[bob]))) % 2;
        return bit == 0 ? alice : bob;
    }
}
