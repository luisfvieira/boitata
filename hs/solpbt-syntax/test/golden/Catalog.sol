// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

contract Catalog {
    struct Entry {
        address owner;
        uint64 value;
    }

    event Created(address indexed, uint64);
    event Registered(address indexed, uint32 indexed, Entry);
    event Batch(uint32[] indexed, uint64);

    error TooLarge(Entry, uint64);
    error Unknown(uint32);
    error NotOwner(address, address);

    uint64 public limit;
    uint32 public count;
    mapping(uint32 => Entry) public entries;

    constructor(uint64 limit_) {
        limit = limit_;
        emit Created(msg.sender, limit_);
    }

    function register(uint64 value) public returns (uint32 id) {
        Entry memory e = Entry(msg.sender, value);
        if (value > limit) {
            revert TooLarge(e, limit);
        }
        count += 1;
        id = count;
        entries[id] = e;
        emit Registered(msg.sender, id, e);
    }

    function update(uint32 id, uint64 value) public {
        Entry storage e = entries[id];
        require(e.owner != address(0), Unknown(id));
        require(e.owner == msg.sender, NotOwner(msg.sender, e.owner));
        e.value = value;
        emit Registered(msg.sender, id, e);
    }

    function registerMany(uint64[] memory values) public returns (uint64 total) {
        uint32[] memory ids = new uint32[](values.length);
        uint256 i = 0;
        while (i < values.length) {
            uint32 id = register(values[i]);
            ids[i] = id;
            total += values[i];
            i += 1;
        }
        emit Batch(ids, total);
    }
}
