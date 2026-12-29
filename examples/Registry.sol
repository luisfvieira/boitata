// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Arrays, structs e enums em storage (incremento 3a da F3b, ADR 0011): um array dinâmico de
/// structs com um array fixo dentro, um enum, ponteiros de storage, push/pop/delete, cópia de
/// storage para storage, conversões de e para o enum, um array fixo público e getters. Os
/// resultados esperados estão em hs/solpbt-core/test e, confirmados no EVM, em
/// tests/semantica/test/ExamplesF3b.t.sol.
contract Registry {
    enum Status { Open, Done, Cancelled }

    struct Task {
        uint32 id;
        address owner;
        Status status;
        uint8[3] scores;
    }

    Task[] public tasks;
    mapping(address => uint256[]) internal owned;
    uint16[4] public slots;
    uint32 public nextId;

    function add() public returns (uint256) {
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

    function scoreOf(uint256 i, uint256 k) public view returns (uint8) {
        return tasks[i].scores[k];
    }

    function setStatus(uint256 i, uint8 s) public {
        tasks[i].status = Status(s);
    }

    function statusOf(uint256 i) public view returns (Status) {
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

    function count() public view returns (uint256) {
        return tasks.length;
    }

    function ownedCount(address who) public view returns (uint256) {
        return owned[who].length;
    }

    function setSlot(uint256 i, uint16 v) public {
        slots[i] = v;
    }
}

/// Contrato de teste (F11b): `boitata test examples/Registry.sol` confere o invariante depois de
/// cada passo.
contract RegistryTest {
    Registry public immutable registry;

    constructor(Registry r) {
        registry = r;
    }

    /// Só add cria tarefas, e cada uma ganha um identificador novo.
    function invariant_countWithinIds() public view returns (bool) {
        return registry.count() <= registry.nextId();
    }
}
