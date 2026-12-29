// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Eventos e erros customizados (incremento 4 da F3b, ADR 0014): eventos com structs e arrays,
/// parâmetros indexed (inclusive um array), um evento emitido pelo construtor, erros com struct
/// e require com erro customizado. Os resultados esperados estão em hs/solpbt-core/test e,
/// confirmados no EVM, em tests/semantica/test/ExamplesF3b.t.sol.
contract Catalog {
    struct Entry {
        address owner;
        uint64 value;
    }

    event Created(address indexed by, uint64 limit);
    event Registered(address indexed owner, uint32 indexed id, Entry entry);
    event Batch(uint32[] indexed ids, uint64 total);

    error TooLarge(Entry entry, uint64 limit);
    error Unknown(uint32 id);
    error NotOwner(address caller, address owner);

    uint64 public limit;
    uint32 public count;
    mapping(uint32 => Entry) public entries;

    constructor(uint64 limit_) {
        limit = limit_;
        emit Created(msg.sender, limit_);
    }

    function register(uint64 value) public returns (uint32 id) {
        Entry memory e = Entry(msg.sender, value);
        if (value > limit) revert TooLarge(e, limit);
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

/// Contrato de teste (F11b): `boitata test examples/Catalog.sol` move o catálogo pelo contrato
/// de teste e confere os identificadores com asserts.
contract CatalogTest {
    Catalog public immutable catalog;

    constructor(Catalog c) {
        catalog = c;
    }

    /// register devolve identificadores sequenciais, e count acompanha.
    function registerOne(uint64 value) public {
        uint32 before = catalog.count();
        uint32 id = catalog.register(value);
        assert(id == before + 1 && catalog.count() == id);
    }
}
