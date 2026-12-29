// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Declarações de nível de arquivo e nomes qualificados: structs, enums, eventos e erros de arquivo e de interface; tipos D.T (também no próprio contrato), D.E.V, construtor D.S(...) posicional e nomeado, emit/revert/require com nome qualificado, type(D.E).max; structs e enums de outro contrato em chamadas externas.
pragma solidity ^0.8.27;

enum Level { Low, High }

struct Tag {
    Level level;
    Registry.Entry entry;
}

event Tagged(address indexed who, Level level);

error Denied(address who);

interface IRegistry {
    enum Kind { Plain, Special }

    struct Item {
        Kind kind;
        uint64 amount;
    }

    event Stored(uint256 indexed id, Item item);

    error Missing(uint256 id);

    function get(uint256 id) external view returns (Item memory);

    function put(uint256 id, Item memory item) external;
}

contract Registry {
    struct Entry {
        uint64 amount;
        Level level;
    }

    error NotFound(uint256 id);

    mapping(uint256 => IRegistry.Item) internal items;
    Registry.Entry public last;

    function get(uint256 id) external view returns (IRegistry.Item memory r) {
        r = items[id];
        if (r.amount == 0) revert IRegistry.Missing(id);
    }

    function put(uint256 id, IRegistry.Item memory item) external {
        require(item.amount > 0, NotFound(id));
        items[id] = item;
        last = Entry(item.amount, Level.High);
        emit IRegistry.Stored(id, item);
    }

    function maxKind() external pure returns (IRegistry.Kind) {
        return type(IRegistry.Kind).max;
    }
}

contract Client {
    IRegistry public registry;
    Tag public tag;

    constructor(IRegistry r) {
        registry = r;
    }

    function store(uint256 id, uint64 amount) external {
        if (amount > 1000) revert Denied(msg.sender);
        registry.put(id, IRegistry.Item(IRegistry.Kind.Special, amount));
        emit Tagged(msg.sender, Level.Low);
    }

    function amountOf(uint256 id) external view returns (uint64) {
        IRegistry.Item memory it = registry.get(id);
        require(it.kind == IRegistry.Kind.Special, IRegistry.Missing(id));
        return it.amount;
    }

    function remember(uint64 amount) external {
        tag = Tag({entry: Registry.Entry(amount, Level.High), level: Level.Low});
    }
}
