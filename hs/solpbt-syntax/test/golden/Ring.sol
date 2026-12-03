// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

contract Ring {
    uint256 constant SIZE = 4;
    uint256 constant HISTORY = uint256(SIZE) * 2;

    struct Window {
        uint64[4] values;
        uint8 count;
    }

    error Empty();

    Window window;
    uint64[8] public history;
    uint256 public pushes;
    address public watcher;
    bool public notified;
    bytes4 public tag = 0x52494e47;

    constructor(address w) {
        watcher = w;
    }

    function push(uint64 v) external {
        window.values[pushes % SIZE] = v;
        history[pushes % HISTORY] = v;
        if (uint256(window.count) < SIZE) {
            window.count += 1;
        }
        pushes += 1;
        (notified, ) = watcher.call("");
    }

    function count() external view returns (uint8 c) {
        c = window.count;
    }

    function sum() public view returns (uint256 s) {
        uint256 i = 0;
        while (i < uint256(window.count)) {
            s += uint256(window.values[i]);
            i += 1;
        }
    }

    function average() external view returns (uint256 a) {
        if (window.count == 0) {
            revert Empty();
        }
        uint256 total = sum();
        a = total / uint256(window.count);
    }

    function snapshot() external view returns (uint64[4] memory s) {
        s = window.values;
    }

    function tagWidth() external view returns (uint8 w) {
        w = tag.length;
    }
}

contract Watcher {
    uint256 public pings;

    fallback() external {
        pings += 1;
    }
}

contract RingTest {
    Ring public ring;

    constructor(Ring r) {
        ring = r;
    }

    function invariant_countFollowsPushes() external view returns (bool r) {
        uint256 p = ring.pushes();
        uint8 c = ring.count();
        return uint256(c) == (p < 4 ? p : uint256(4));
    }
}
