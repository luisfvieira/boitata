// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base, Vm} from "./Base.sol";

/// Eventos e erros customizados (F3b, incremento 4, ADR 0014).
contract EventTarget {
    struct P {
        address who;
        uint64[] vs;
    }

    enum Kind { A, B, C }

    event Plain(uint64[] xs, uint256 r);
    event Indexed(uint64[] indexed xs, uint256 r);
    event Deep(P p, uint64[2] pair);
    event Tick(uint256 n);

    error Bad(P p, uint64[] xs);
    error WithEnum(Kind k, uint8 n);

    uint256 public counter;

    function bump(uint64[] memory a) internal pure returns (uint256) {
        a[0] = 9;
        return 1;
    }

    function bumped(uint64[] memory a) internal pure returns (uint64[] memory) {
        a[0] = 9;
        return a;
    }

    function one() internal pure returns (uint64[] memory a) {
        a = new uint64[](1);
    }

    function emitAfterArguments() external {
        uint64[] memory a = one();
        emit Plain(a, bump(a));
    }

    function indexedReference() external {
        uint64[] memory a = one();
        emit Indexed(a, bump(a));
    }

    function customErrorAfterArguments() external pure {
        uint64[] memory a = one();
        P memory p = P(address(7), a);
        revert Bad(p, bumped(a));
    }

    function deep() external {
        uint64[] memory v = new uint64[](2);
        v[0] = 5;
        v[1] = 6;
        uint64[2] memory pair;
        pair[1] = 8;
        emit Deep(P(msg.sender, v), pair);
    }

    function order() external {
        emit Tick(1);
        counter += 1;
        emit Tick(2);
        emit Tick(3);
    }

    function emitThenRevert() external {
        emit Tick(4);
        counter += 1;
        revert Bad(P(address(0), new uint64[](0)), new uint64[](0));
    }
}

/// O construtor emite eventos como qualquer função.
contract EventCtor {
    event Born(address by, uint64[] seed);

    constructor(uint64[] memory seed) {
        emit Born(msg.sender, seed);
    }
}

contract EventsTest is Base {
    EventTarget internal t;

    function setUp() public {
        t = new EventTarget();
    }

    /// Distingue os geradores: `++a + a` vale 3 no legado e 4 no via-IR (seção "Disciplina de
    /// efeitos" da especificação).
    function viaIR() internal pure returns (bool) {
        uint256 a = 1;
        return (++a + a) == 4;
    }

    function topicOf(uint64 x) internal pure returns (bytes32) {
        return keccak256(abi.encode(uint256(x)));
    }

    /// Argumentos não indexados de tipo referência são codificados depois de todos os
    /// argumentos avaliados, nos dois geradores: `prof` em S-Emit usa o estado final.
    function test_emitAfterArguments() public {
        vm.recordLogs();
        t.emitAfterArguments();
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1, "one event");
        (uint64[] memory xs, uint256 r) = abi.decode(logs[0].data, (uint64[], uint256));
        require(xs.length == 1 && xs[0] == 9 && r == 1, "payload sees the write made by bump");
    }

    /// O hash de um argumento indexado de tipo referência depende do gerador: o legado o
    /// calcula antes de avaliar os demais argumentos, o via-IR depois (R-INDEXED-REF).
    function test_indexedReferenceTopic() public {
        vm.recordLogs();
        t.indexedReference();
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1 && logs[0].topics.length == 2, "one event, one indexed topic");
        if (viaIR()) {
            require(logs[0].topics[1] == topicOf(9), "via-IR hashes after the other arguments");
        } else {
            require(logs[0].topics[1] == topicOf(0), "legacy hashes before the other arguments");
        }
    }

    /// Os argumentos de um erro customizado também são codificados no fim: `p` compartilha o
    /// array que `bumped` altera.
    function test_customErrorAfterArguments() public {
        uint64[] memory a = new uint64[](1);
        a[0] = 9;
        EventTarget.P memory p = EventTarget.P(address(7), a);
        expectRevert(address(t), abi.encodeCall(t.customErrorAfterArguments, ()),
            abi.encodeWithSelector(EventTarget.Bad.selector, p, a));
    }

    /// A assinatura canônica de um erro: structs como tuplas, enums como uint8.
    function test_customErrorSignature() public pure {
        require(EventTarget.Bad.selector == bytes4(keccak256("Bad((address,uint64[]),uint64[])")),
            "struct parameter as a tuple");
        require(EventTarget.WithEnum.selector == bytes4(keccak256("WithEnum(uint8,uint8)")),
            "enum parameter as uint8");
    }

    /// Structs e arrays em eventos são codificados por inteiro (valores profundos).
    function test_deepEventArguments() public {
        vm.recordLogs();
        t.deep();
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1, "one event");
        (EventTarget.P memory p, uint64[2] memory pair) =
            abi.decode(logs[0].data, (EventTarget.P, uint64[2]));
        require(p.who == address(this) && p.vs.length == 2 && p.vs[0] == 5 && p.vs[1] == 6,
            "struct with array");
        require(pair[0] == 0 && pair[1] == 8, "fixed array");
    }

    /// O log guarda os eventos na ordem de emissão.
    function test_eventOrder() public {
        vm.recordLogs();
        t.order();
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 3, "three events");
        for (uint256 i = 0; i < 3; i++) {
            require(abi.decode(logs[i].data, (uint256)) == i + 1, "emission order");
            require(logs[i].emitter == address(t), "emitter");
        }
    }

    /// Uma transação revertida não deixa eventos.
    function test_revertDiscardsEvents() public {
        vm.recordLogs();
        (bool ok,) = address(t).call(abi.encodeCall(t.emitThenRevert, ()));
        require(!ok, "reverts");
        require(vm.getRecordedLogs().length == 0, "no events");
        require(t.counter() == 0, "state rolled back");
    }

    /// Eventos emitidos pelo construtor.
    function test_constructorEvent() public {
        uint64[] memory seed = new uint64[](1);
        seed[0] = 3;
        vm.recordLogs();
        EventCtor c = new EventCtor(seed);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1 && logs[0].emitter == address(c), "one event from the new contract");
        (address by, uint64[] memory s) = abi.decode(logs[0].data, (address, uint64[]));
        require(by == address(this) && s.length == 1 && s[0] == 3, "payload");
    }
}
