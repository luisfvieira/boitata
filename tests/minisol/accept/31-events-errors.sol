// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Eventos e erros do contrato com structs e arrays (indexed inclusive), emit no construtor, argumento de storage copiado, revert e require com erro customizado.
pragma solidity ^0.8.27;

contract EventsErrors {
    struct Item {
        address owner;
        uint64[] tags;
    }

    event Created(address indexed by);
    event Stored(uint256 indexed key, Item item, uint8[2] pair);
    event Keys(uint256[] indexed keys);
    event Nothing();

    error Missing(uint256 key);
    error Invalid(Item item, uint8 code);

    mapping(uint256 => Item) internal items;

    constructor() {
        emit Created(msg.sender);
    }

    function store(uint256 key, uint64[] memory tags) public {
        Item memory it = Item(msg.sender, tags);
        if (tags.length == 0) revert Invalid(it, 1);
        items[key] = it;
        uint8[2] memory pair;
        emit Stored(key, items[key], pair);
    }

    function check(uint256 key) public view returns (address) {
        require(items[key].owner != address(0), Missing(key));
        return items[key].owner;
    }

    function keys(uint256[] memory ks) public {
        emit Keys(ks);
        emit Nothing();
    }
}
