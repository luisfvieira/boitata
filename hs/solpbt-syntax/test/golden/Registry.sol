// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

contract Registry {
    struct Task {
        uint32 id;
        address owner;
        Status status;
        uint8[3] scores;
    }

    enum Status { Open, Done, Cancelled }

    Task[] public tasks;
    mapping(address => uint256[]) owned;
    uint16[4] public slots;
    uint32 public nextId;

    function add() public returns (uint256 r) {
        tasks.push();
        Task storage t = tasks[tasks.length - 1];
        t.id = nextId;
        t.owner = msg.sender;
        nextId += 1;
        owned[msg.sender].push(tasks.length - 1);
        return tasks.length - 1;
    }

    function finish(uint256 i) public {
        Task storage t = tasks[i];
        require(t.owner == msg.sender, "not owner");
        require(t.status == Status.Open, "not open");
        t.status = Status.Done;
    }

    function score(uint256 i, uint256 k, uint8 v) public {
        tasks[i].scores[k] = v;
    }

    function scoreOf(uint256 i, uint256 k) public view returns (uint8 r) {
        return tasks[i].scores[k];
    }

    function setStatus(uint256 i, uint8 s) public {
        tasks[i].status = Status(s);
    }

    function statusOf(uint256 i) public view returns (Status r) {
        return tasks[i].status;
    }

    function removeLast() public {
        tasks.pop();
    }

    function clear(uint256 i) public {
        delete tasks[i];
    }

    function copy(uint256 from, uint256 to) public {
        tasks[to] = tasks[from];
    }

    function count() public view returns (uint256 r) {
        return tasks.length;
    }

    function ownedCount(address who) public view returns (uint256 r) {
        return owned[who].length;
    }

    function setSlot(uint256 i, uint16 v) public {
        slots[i] = v;
    }
}
