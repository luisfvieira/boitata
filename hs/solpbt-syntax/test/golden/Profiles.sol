// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

contract Profiles {
    string public constant VERSION = "profiles-1";

    struct Profile {
        string name;
        string bio;
        uint32 updates;
    }

    event Registered(address indexed, string indexed, string);

    error NameTaken(string, address);

    string public lastName;
    mapping(address => Profile) public profiles;
    mapping(string => address) public ownerOf;
    string[] public names;

    function register(string memory name, string memory bio) public {
        address current = ownerOf[name];
        if (current != address(0)) {
            revert NameTaken(name, current);
        }
        ownerOf[profiles[msg.sender].name] = address(0);
        profiles[msg.sender] = Profile(name, bio, profiles[msg.sender].updates + 1);
        ownerOf[name] = msg.sender;
        names.push(name);
        lastName = name;
        emit Registered(msg.sender, name, bio);
    }

    function clear() public {
        ownerOf[profiles[msg.sender].name] = address(0);
        delete profiles[msg.sender];
    }

    function nameOf(address who) public view returns (string memory r) {
        return profiles[who].name;
    }

    function count() public view returns (uint256 r) {
        return names.length;
    }

    function check(address who, string memory reason) public view {
        require(ownerOf[profiles[who].name] == who, reason);
    }

    function fail(string memory reason) public pure {
        revert(reason);
    }
}

contract Prober {
    Profiles public target;
    string public lastError;

    constructor(Profiles t) {
        target = t;
    }

    function probe(string memory reason) public {
        try target.fail(reason) {
            lastError = "";
        } catch Error(string memory reason_1) {
            lastError = reason_1;
        }
    }
}
