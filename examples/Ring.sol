// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

// Uma janela móvel de leituras (F13d, ADR 0034). Os tamanhos dos arrays são dados por
// constantes, a largura da etiqueta é `tag.length` de um bytes4, e o resultado do aviso ao
// observador, uma chamada de baixo nível, vai direto para uma variável de estado.

contract Ring {
    uint256 constant SIZE = 4;
    uint256 constant HISTORY = SIZE * 2;

    struct Window {
        uint64[SIZE] values;
        uint8 count;
    }

    error Empty();

    Window internal window;
    uint64[HISTORY] public history;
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
        for (uint256 i = 0; i < uint256(window.count); i++) {
            s += window.values[i];
        }
    }

    function average() external view returns (uint256 a) {
        if (window.count == 0) {
            revert Empty();
        }
        a = sum() / uint256(window.count);
    }

    function snapshot() external view returns (uint64[SIZE] memory s) {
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
        uint256 c = uint256(ring.count());
        return c == (p < 4 ? p : 4);
    }
}
