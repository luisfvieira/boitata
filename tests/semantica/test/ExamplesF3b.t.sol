// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base, Vm} from "./Base.sol";
import {ValueTypes} from "examples/ValueTypes.sol";
import {Registry} from "examples/Registry.sol";
import {Ledger} from "examples/Ledger.sol";
import {Payroll} from "examples/Payroll.sol";
import {Catalog} from "examples/Catalog.sol";
import {FeeVault} from "examples/FeeVault.sol";
import {Timelock} from "examples/Timelock.sol";
import {Crowdfund} from "examples/Crowdfund.sol";
import {Vault, Saver, Attacker, IReceiver} from "examples/Vault.sol";
import {VulnerableBank, IBank, Attacker as BankAttacker} from "examples/Bank.sol";

/// Confirma no EVM os resultados que os testes Haskell do primeiro incremento da F3b
/// (hs/solpbt-core/test/Main.hs, grupo "ValueTypes") esperam do interpretador extraído para
/// examples/ValueTypes.sol. Cada teste aqui tem um correspondente lá, com os mesmos valores.
contract ExamplesF3bTest is Base {
    ValueTypes internal v;

    function setUp() public {
        v = new ValueTypes();
    }

    function ret(bytes memory callData, bytes memory expected) internal {
        expectReturn(address(v), callData, expected);
    }

    function panic(bytes memory callData, uint256 code) internal {
        expectPanic(address(v), callData, code);
    }

    function test_f3bSignedDiv() public {
        ret(abi.encodeCall(v.quotient, (-7, 2)), abi.encode(int8(-3)));
        ret(abi.encodeCall(v.remainder, (-7, 2)), abi.encode(int8(-1)));
        ret(abi.encodeCall(v.quotient, (7, -2)), abi.encode(int8(-3)));
        ret(abi.encodeCall(v.remainder, (7, -2)), abi.encode(int8(1)));
        panic(abi.encodeCall(v.quotient, (-128, -1)), 0x11);
        ret(abi.encodeCall(v.remainder, (-128, -1)), abi.encode(int8(0)));
        panic(abi.encodeCall(v.quotient, (5, 0)), 0x12);
        panic(abi.encodeCall(v.remainder, (5, 0)), 0x12);
    }

    function test_f3bNegate() public {
        ret(abi.encodeCall(v.negate, (5)), abi.encode(int8(-5)));
        panic(abi.encodeCall(v.negate, (-128)), 0x11);
        ret(abi.encodeCall(v.negateUnchecked, (-128)), abi.encode(int8(-128)));
    }

    function test_f3bPower() public {
        ret(abi.encodeCall(v.power, (2, 7)), abi.encode(uint8(128)));
        ret(abi.encodeCall(v.power, (0, 0)), abi.encode(uint8(1)));
        ret(abi.encodeCall(v.power, (3, 5)), abi.encode(uint8(243)));
        panic(abi.encodeCall(v.power, (2, 8)), 0x11);
        // Expoentes maiores que a largura: o interpretador não calcula a potência (pow_int).
        uint256 big = 2 ** 200;
        ret(abi.encodeCall(v.powerUnchecked, (3, big + 5)), abi.encode(int8(-13)));
        ret(abi.encodeCall(v.powerUnchecked, (-1, big)), abi.encode(int8(1)));
        ret(abi.encodeCall(v.powerUnchecked, (-1, big + 1)), abi.encode(int8(-1)));
        ret(abi.encodeCall(v.powerUnchecked, (2, 300)), abi.encode(int8(0)));
        ret(abi.encodeCall(v.powerUnchecked, (-2, 7)), abi.encode(int8(-128)));
    }

    function test_f3bShifts() public {
        ret(abi.encodeCall(v.shiftLeft, (-5, 1)), abi.encode(int16(-10)));
        ret(abi.encodeCall(v.shiftRight, (-5, 1)), abi.encode(int16(-3)));
        ret(abi.encodeCall(v.shiftLeft, (16384, 1)), abi.encode(int16(-32768)));
        ret(abi.encodeCall(v.shiftRight, (16384, 1)), abi.encode(int16(8192)));
        ret(abi.encodeCall(v.shiftLeft, (-1, 200)), abi.encode(int16(0)));
        ret(abi.encodeCall(v.shiftRight, (-1, 200)), abi.encode(int16(-1)));
        ret(abi.encodeCall(v.shiftRight, (1000, 16)), abi.encode(int16(0)));
    }

    function test_f3bBitwise() public {
        ret(abi.encodeCall(v.bitAnd, (-6, 13)), abi.encode(int8(8)));
        ret(abi.encodeCall(v.bitOr, (-6, 13)), abi.encode(int8(-1)));
        ret(abi.encodeCall(v.bitXor, (-6, 13)), abi.encode(int8(-9)));
        ret(abi.encodeCall(v.bitNot, (-6)), abi.encode(int8(5)));
    }

    function test_f3bBytes() public {
        ret(abi.encodeCall(v.byteAt, (bytes2(0x1234), 1)), abi.encode(bytes1(0x34)));
        panic(abi.encodeCall(v.byteAt, (bytes2(0x1234), 2)), 0x32);
        ret(abi.encodeCall(v.widen, (bytes2(0x1234))), abi.encode(bytes4(0x12340000)));
        ret(abi.encodeCall(v.narrow, (bytes2(0x1234))), abi.encode(bytes1(0x12)));
        ret(abi.encodeCall(v.bytesToUint, (bytes2(0x1234))), abi.encode(uint16(0x1234)));
    }

    function test_f3bConversions() public {
        ret(abi.encodeCall(v.toUint16, (-1)), abi.encode(uint16(65535)));
        ret(abi.encodeCall(v.toInt8, (-1)), abi.encode(int8(-1)));
        ret(abi.encodeCall(v.toInt256, (-1)), abi.encode(int256(-1)));
        ret(abi.encodeCall(v.toInt8, (300)), abi.encode(int8(44)));
        ret(abi.encodeCall(v.toUint16, (-200)), abi.encode(uint16(65336)));
        ret(abi.encodeCall(v.toInt8, (-200)), abi.encode(int8(56)));
    }

    function test_f3bChoose() public {
        ret(abi.encodeCall(v.choose, (true, 1, 2)), abi.encode(uint8(1)));
        ret(abi.encodeCall(v.choose, (false, 1, 2)), abi.encode(uint8(2)));
    }

    function test_f3bStore() public {
        v.store(10);
        require(v.last() == 9, "last = 9");
        panic(abi.encodeCall(v.store, (-32768)), 0x11);
        require(v.last() == 9, "state unchanged");
    }

    /// Argumento int8 fora da faixa (palavra ABI que não é um int8): revert sem dados.
    function test_f3bBadIntArgument() public {
        bytes memory data = abi.encodeWithSelector(v.negate.selector, uint256(128));
        expectRevert(address(v), data, "");
    }
}

/// Confirma no EVM os resultados que os testes Haskell do incremento 3a da F3b
/// (hs/solpbt-core/test/Main.hs, grupo "Registry") esperam do interpretador extraído para
/// examples/Registry.sol. O estado inicial é o mesmo: alice cria a tarefa 0 e bob a tarefa 1.
contract ExamplesF3bRegistryTest is Base {
    Registry internal r;
    address internal constant alice = address(0xA11CE);
    address internal constant bob = address(0xB0B);

    function setUp() public {
        r = new Registry();
        vm.prank(alice);
        require(r.add() == 0, "add alice");
        vm.prank(bob);
        require(r.add() == 1, "add bob");
    }

    function ret(bytes memory callData, bytes memory expected) internal {
        expectReturn(address(r), callData, expected);
    }

    function asAlice(bytes memory callData) internal {
        vm.prank(alice);
        (bool ok,) = address(r).call(callData);
        require(ok, "call failed");
    }

    function test_registryAdd() public {
        ret(abi.encodeCall(r.count, ()), abi.encode(uint256(2)));
        ret(abi.encodeCall(r.nextId, ()), abi.encode(uint32(2)));
        ret(abi.encodeCall(r.ownedCount, (alice)), abi.encode(uint256(1)));
        ret(abi.encodeCall(r.tasks, (0)), abi.encode(uint32(0), alice, uint8(0)));
        ret(abi.encodeCall(r.tasks, (1)), abi.encode(uint32(1), bob, uint8(0)));
    }

    function test_registryGetterOutOfRange() public {
        expectRevert(address(r), abi.encodeCall(r.tasks, (2)), "");
        expectRevert(address(r), abi.encodeCall(r.slots, (4)), "");
    }

    function test_registryFinish() public {
        vm.prank(bob);
        expectRevert(address(r), abi.encodeCall(r.finish, (0)), errorData("not owner"));
        asAlice(abi.encodeCall(r.finish, (0)));
        ret(abi.encodeCall(r.statusOf, (0)), abi.encode(uint8(1)));
        vm.prank(alice);
        expectRevert(address(r), abi.encodeCall(r.finish, (0)), errorData("not open"));
    }

    function test_registryScores() public {
        asAlice(abi.encodeCall(r.score, (0, 2, 7)));
        ret(abi.encodeCall(r.scoreOf, (0, 2)), abi.encode(uint8(7)));
        expectPanic(address(r), abi.encodeCall(r.score, (0, 3, 1)), 0x32);
        expectPanic(address(r), abi.encodeCall(r.scoreOf, (5, 0)), 0x32);
    }

    function test_registryEnumConversion() public {
        asAlice(abi.encodeCall(r.setStatus, (1, 2)));
        ret(abi.encodeCall(r.statusOf, (1)), abi.encode(uint8(2)));
        expectPanic(address(r), abi.encodeCall(r.setStatus, (1, 3)), 0x21);
    }

    function test_registryDeepCopy() public {
        asAlice(abi.encodeCall(r.score, (0, 2, 7)));
        asAlice(abi.encodeCall(r.finish, (0)));
        asAlice(abi.encodeCall(r.copy, (0, 1)));
        ret(abi.encodeCall(r.tasks, (1)), abi.encode(uint32(0), alice, uint8(1)));
        asAlice(abi.encodeCall(r.score, (0, 2, 9)));
        ret(abi.encodeCall(r.scoreOf, (1, 2)), abi.encode(uint8(7)));
        ret(abi.encodeCall(r.scoreOf, (0, 2)), abi.encode(uint8(9)));
    }

    function test_registryDelete() public {
        asAlice(abi.encodeCall(r.score, (1, 0, 4)));
        asAlice(abi.encodeCall(r.clear, (1)));
        ret(abi.encodeCall(r.tasks, (1)), abi.encode(uint32(0), address(0), uint8(0)));
        ret(abi.encodeCall(r.scoreOf, (1, 0)), abi.encode(uint8(0)));
        ret(abi.encodeCall(r.count, ()), abi.encode(uint256(2)));
    }

    function test_registryPop() public {
        asAlice(abi.encodeCall(r.removeLast, ()));
        asAlice(abi.encodeCall(r.removeLast, ()));
        ret(abi.encodeCall(r.count, ()), abi.encode(uint256(0)));
        expectPanic(address(r), abi.encodeCall(r.removeLast, ()), 0x31);
        ret(abi.encodeCall(r.ownedCount, (alice)), abi.encode(uint256(1)));
    }

    function test_registrySlots() public {
        asAlice(abi.encodeCall(r.setSlot, (3, 500)));
        ret(abi.encodeCall(r.slots, (3)), abi.encode(uint16(500)));
        expectPanic(address(r), abi.encodeCall(r.setSlot, (4, 1)), 0x32);
    }
}

/// Confirma no EVM os resultados que os testes Haskell do incremento 3b da F3b
/// (hs/solpbt-core/test/Main.hs, grupo "Ledger") esperam do interpretador extraído para
/// examples/Ledger.sol. O estado inicial é o mesmo: alice registra (5, 1), bob (9, 2) e
/// alice (7, 3).
contract ExamplesF3bLedgerTest is Base {
    Ledger internal l;
    address internal constant alice = address(0xA11CE);
    address internal constant bob = address(0xB0B);

    function setUp() public {
        l = new Ledger();
        vm.prank(alice);
        l.record(5, 1);
        vm.prank(bob);
        l.record(9, 2);
        vm.prank(alice);
        l.record(7, 3);
    }

    function ret(bytes memory callData, bytes memory expected) internal {
        expectReturn(address(l), callData, expected);
    }

    function panic(bytes memory callData, uint256 code) internal {
        expectPanic(address(l), callData, code);
    }

    function test_ledgerRecord() public {
        ret(abi.encodeCall(l.count, ()), abi.encode(uint256(3)));
        ret(abi.encodeCall(l.bestAmount, ()), abi.encode(uint64(9)));
        ret(abi.encodeCall(l.bestWho, ()), abi.encode(bob));
        ret(abi.encodeCall(l.amountOf, (2)), abi.encode(uint64(7)));
    }

    function test_ledgerTotal() public {
        ret(abi.encodeCall(l.total, ()), abi.encode(uint256(21)));
    }

    function test_ledgerBoosted() public {
        ret(abi.encodeCall(l.boosted, (0, 10)), abi.encode(uint64(15)));
        ret(abi.encodeCall(l.amountOf, (0)), abi.encode(uint64(5)));
        panic(abi.encodeCall(l.boosted, (3, 1)), 0x32);
        panic(abi.encodeCall(l.boosted, (1, type(uint64).max)), 0x11);
    }

    function test_ledgerTagSum() public {
        ret(abi.encodeCall(l.tagSum, (5)), abi.encode(uint256(6)));
        ret(abi.encodeCall(l.tagSum, (2)), abi.encode(uint256(3)));
        ret(abi.encodeCall(l.tagSum, (0)), abi.encode(uint256(0)));
        panic(abi.encodeCall(l.tagSum, (2 ** 64)), 0x41);
    }

    function test_ledgerAliasing() public {
        ret(abi.encodeCall(l.aliasing, (4)), abi.encode(uint64(14)));
        panic(abi.encodeCall(l.aliasing, (type(uint64).max)), 0x11);
    }

    function test_ledgerResetBest() public {
        l.resetBest();
        ret(abi.encodeCall(l.bestAmount, ()), abi.encode(uint64(0)));
        ret(abi.encodeCall(l.bestWho, ()), abi.encode(address(0)));
        ret(abi.encodeCall(l.total, ()), abi.encode(uint256(21)));
    }
}

/// Valores profundos na fronteira ABI (incremento 3c, ADR 0013): examples/Payroll.sol. Cada
/// teste tem um correspondente no grupo "Payroll" de hs/solpbt-core/test/Main.hs.
contract ExamplesF3bPayrollTest is Base {
    Payroll internal p;
    address internal constant alice = address(0xA11CE);
    address internal constant bob = address(0xB0B);
    address internal constant carol = address(0xCA201);

    struct WidePayment {
        address to;
        uint256 amount;
    }

    function setUp() public {
        p = new Payroll(Payroll.Payment(alice, 5));
    }

    function ret(bytes memory callData, bytes memory expected) internal {
        expectReturn(address(p), callData, expected);
    }

    function history(uint64 a, uint64 b, uint64 c) internal pure returns (uint64[] memory h) {
        h = new uint64[](c == 0 ? 2 : 3);
        h[0] = a;
        h[1] = b;
        if (c != 0) h[2] = c;
    }

    function test_payrollDeploy() public {
        ret(abi.encodeCall(p.balanceOf, (alice)), abi.encode(uint64(5)));
        ret(abi.encodeCall(p.stats, ()), abi.encode(uint32(0), uint64(5), Payroll.Payment(alice, 5)));
        ret(abi.encodeCall(p.lastPayment, ()), abi.encode(Payroll.Payment(alice, 5)));
        uint64[] memory h = new uint64[](1);
        h[0] = 5;
        ret(abi.encodeCall(p.history, ()), abi.encode(h));
    }

    function test_payrollBatch() public {
        Payroll.Payment[] memory ps = new Payroll.Payment[](2);
        ps[0] = Payroll.Payment(bob, 3);
        ps[1] = Payroll.Payment(alice, 2);
        ret(abi.encodeCall(p.payBatch, (ps)), abi.encode(uint64(5)));
        ret(abi.encodeCall(p.balanceOf, (alice)), abi.encode(uint64(7)));
        ret(abi.encodeCall(p.balanceOf, (bob)), abi.encode(uint64(3)));
        ret(abi.encodeCall(p.stats, ()), abi.encode(uint32(1), uint64(10), Payroll.Payment(alice, 2)));
        ret(abi.encodeCall(p.history, ()), abi.encode(history(5, 3, 2)));
        ret(abi.encodeCall(p.payBatch, (new Payroll.Payment[](0))), abi.encode(uint64(0)));
        ret(abi.encodeCall(p.stats, ()), abi.encode(uint32(2), uint64(10), Payroll.Payment(alice, 2)));
    }

    function test_payrollSplit() public {
        address[] memory tos = new address[](2);
        tos[0] = bob;
        tos[1] = carol;
        Payroll.Payment[] memory ps = new Payroll.Payment[](2);
        ps[0] = Payroll.Payment(bob, 4);
        ps[1] = Payroll.Payment(carol, 4);
        ret(abi.encodeCall(p.split, (tos, 9)), abi.encode(ps));
        ret(abi.encodeCall(p.balanceOf, (carol)), abi.encode(uint64(4)));
        ret(abi.encodeCall(p.stats, ()), abi.encode(uint32(0), uint64(13), Payroll.Payment(carol, 4)));
        ret(abi.encodeCall(p.history, ()), abi.encode(history(5, 4, 4)));
        expectPanic(address(p), abi.encodeCall(p.split, (new address[](0), 9)), 0x12);
    }

    function test_payrollPick() public {
        uint64[] memory xs = history(10, 20, 30);
        ret(abi.encodeCall(p.pick, (xs, [uint8(2), 0])), abi.encode([uint64(30), 10]));
        expectPanic(address(p), abi.encodeCall(p.pick, (xs, [uint8(0), 3])), 0x32);
    }

    function test_payrollOverflow() public {
        Payroll.Payment[] memory ps = new Payroll.Payment[](1);
        ps[0] = Payroll.Payment(bob, type(uint64).max);
        expectPanic(address(p), abi.encodeCall(p.payBatch, (ps)), 0x11);
        ret(abi.encodeCall(p.balanceOf, (bob)), abi.encode(uint64(0)));
    }

    function test_payrollBadArgs() public {
        WidePayment[] memory ws = new WidePayment[](1);
        ws[0] = WidePayment(bob, 2 ** 64);
        expectRevert(address(p), abi.encodeWithSelector(p.payBatch.selector, ws), "");
        uint256[2] memory idx = [uint256(0), 256];
        expectRevert(address(p), abi.encodeWithSelector(p.pick.selector, history(10, 20, 0), idx), "");
        bytes memory code = abi.encodePacked(type(Payroll).creationCode, abi.encode(WidePayment(alice, 2 ** 64)));
        address made;
        assembly {
            made := create(0, add(code, 0x20), mload(code))
        }
        require(made == address(0), "constructor with an invalid argument reverts");
    }
}

/// Eventos e erros customizados (incremento 4, ADR 0014): examples/Catalog.sol. Cada teste tem
/// um correspondente no grupo "Catalog" de hs/solpbt-core/test/Main.hs. O log abstrato guarda
/// os valores dos parâmetros indexed; aqui eles são conferidos nos tópicos.
contract ExamplesF3bCatalogTest is Base {
    Catalog internal c;
    address internal constant alice = address(0xA11CE);
    address internal constant bob = address(0xB0B);

    bytes32 internal constant CREATED = keccak256("Created(address,uint64)");
    bytes32 internal constant REGISTERED = keccak256("Registered(address,uint32,(address,uint64))");
    bytes32 internal constant BATCH = keccak256("Batch(uint32[],uint64)");

    function setUp() public {
        vm.recordLogs();
        vm.prank(alice);
        c = new Catalog(100);
    }

    function topic(address a) internal pure returns (bytes32) {
        return bytes32(uint256(uint160(a)));
    }

    function checkRegistered(Vm.Log memory l, address owner, uint32 id, uint64 value) internal view {
        require(l.emitter == address(c) && l.topics.length == 3, "Registered: emitter and topics");
        require(l.topics[0] == REGISTERED && l.topics[1] == topic(owner), "Registered: owner");
        require(l.topics[2] == bytes32(uint256(id)), "Registered: id");
        require(keccak256(l.data) == keccak256(abi.encode(Catalog.Entry(owner, value))), "Registered: entry");
    }

    function register(address who, uint64 value) internal returns (uint32) {
        vm.prank(who);
        return c.register(value);
    }

    function test_catalogDeploy() public {
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1 && logs[0].emitter == address(c), "one event from the constructor");
        require(logs[0].topics[0] == CREATED && logs[0].topics[1] == topic(alice), "Created(alice, ...)");
        require(abi.decode(logs[0].data, (uint64)) == 100, "limit");
    }

    function test_catalogRegister() public {
        vm.getRecordedLogs();
        require(register(alice, 5) == 1, "returns the id");
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1, "one event");
        checkRegistered(logs[0], alice, 1, 5);
        (address owner, uint64 value) = c.entries(1);
        require(owner == alice && value == 5, "stored");
    }

    function test_catalogTooLarge() public {
        vm.getRecordedLogs();
        vm.prank(alice);
        expectRevert(address(c), abi.encodeCall(c.register, (101)),
            abi.encodeWithSelector(Catalog.TooLarge.selector, Catalog.Entry(alice, 101), uint64(100)));
        require(vm.getRecordedLogs().length == 0, "no events");
        require(c.count() == 0, "count unchanged");
    }

    function test_catalogUpdate() public {
        register(alice, 5);
        expectRevert(address(c), abi.encodeCall(c.update, (9, 7)),
            abi.encodeWithSelector(Catalog.Unknown.selector, uint32(9)));
        vm.prank(bob);
        expectRevert(address(c), abi.encodeCall(c.update, (1, 7)),
            abi.encodeWithSelector(Catalog.NotOwner.selector, bob, alice));
        vm.getRecordedLogs();
        vm.prank(alice);
        c.update(1, 7);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1, "one event");
        checkRegistered(logs[0], alice, 1, 7);
    }

    function test_catalogRegisterMany() public {
        register(alice, 5);
        vm.getRecordedLogs();
        uint64[] memory values = new uint64[](3);
        values[0] = 1;
        values[1] = 2;
        values[2] = 3;
        vm.prank(bob);
        require(c.registerMany(values) == 6, "total");
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 4, "three Registered and one Batch");
        checkRegistered(logs[0], bob, 2, 1);
        checkRegistered(logs[1], bob, 3, 2);
        checkRegistered(logs[2], bob, 4, 3);
        uint32[] memory ids = new uint32[](3);
        ids[0] = 2;
        ids[1] = 3;
        ids[2] = 4;
        require(logs[3].topics[0] == BATCH && logs[3].topics[1] == keccak256(abi.encodePacked(ids)),
            "Batch: indexed array as the hash of its elements");
        require(abi.decode(logs[3].data, (uint64)) == 6, "Batch: total");
    }

    function test_catalogRegisterManyReverts() public {
        vm.getRecordedLogs();
        uint64[] memory values = new uint64[](2);
        values[0] = 1;
        values[1] = 200;
        vm.prank(bob);
        expectRevert(address(c), abi.encodeCall(c.registerMany, (values)),
            abi.encodeWithSelector(Catalog.TooLarge.selector, Catalog.Entry(bob, 200), uint64(100)));
        require(vm.getRecordedLogs().length == 0, "no events");
        require(c.count() == 0, "count unchanged");
    }
}

/// examples/FeeVault.sol (incremento 5 da F3b): os mesmos valores do grupo "FeeVault" de
/// hs/solpbt-core/test/Main.hs.
contract ExamplesF3bFeeVaultTest is Base {
    FeeVault internal f;
    address internal constant alice = address(0xA11CE);
    address internal constant bob = address(0xB0B);

    bytes32 internal constant DEPOSITED = keccak256("Deposited(address,uint64,uint64)");

    function setUp() public {
        vm.prank(alice);
        f = new FeeVault(250, 0);
    }

    function deployReverts(uint16 fee, uint64 cap) internal returns (bytes memory) {
        try new FeeVault(fee, cap) returns (FeeVault) {
            revert("expected revert");
        } catch (bytes memory data) {
            return data;
        }
    }

    function test_feeVaultGetters() public view {
        require(f.BPS() == 10000, "public constant");
        require(f.owner() == alice && f.fee() == 250, "immutables");
        require(f.cap() == 2 ** 40, "cap = CAP");
        require(f.deployedAt() == 1, "immutable initializer reads block.timestamp");
    }

    function test_feeVaultFeeTooHigh() public {
        bytes memory data = deployReverts(600, 0);
        require(same(data, abi.encodeWithSelector(FeeVault.FeeTooHigh.selector, uint16(600), uint16(500))),
            "FeeTooHigh(600, 500)");
    }

    function test_feeVaultCapBranch() public {
        require(new FeeVault(100, 5000).cap() == 5000, "reassigned in the branch");
        require(new FeeVault(100, 2 ** 41).cap() == 2 ** 40, "kept CAP");
    }

    function test_feeVaultDeposit() public {
        expectRevert(address(f), abi.encodeCall(FeeVault.deposit, (1000)),
            abi.encodeWithSelector(FeeVault.BelowMinimum.selector, uint64(1000)));
        vm.recordLogs();
        vm.prank(bob);
        f.deposit(4000);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1 && logs[0].topics[0] == DEPOSITED, "one event");
        require(logs[0].topics[1] == bytes32(uint256(uint160(bob))), "who");
        (uint64 net, uint64 fee) = abi.decode(logs[0].data, (uint64, uint64));
        require(net == 3900 && fee == 100, "net and fee");
        require(f.balances(bob) == 3900 && f.collected() == 100 && f.total() == 4000, "state");
    }

    function test_feeVaultOverCap() public {
        FeeVault g = new FeeVault(100, 5000);
        vm.prank(bob);
        g.deposit(4000);
        vm.prank(bob);
        expectRevert(address(g), abi.encodeCall(FeeVault.deposit, (2000)),
            abi.encodeWithSelector(FeeVault.OverCap.selector, uint64(6000), uint64(5000)));
    }

    function test_feeVaultWithdrawFees() public {
        vm.prank(bob);
        f.deposit(4000);
        vm.prank(bob);
        expectRevert(address(f), abi.encodeCall(FeeVault.withdrawFees, ()), errorData("not owner"));
        vm.prank(alice);
        require(f.withdrawFees() == 100, "owner withdraws");
        require(f.collected() == 0, "reset");
    }

    function test_feeVaultWrapped() public view {
        require(f.wrapped() == 4464, "BPS * 7 in unchecked");
    }
}

/// examples/Timelock.sol (incremento 6 da F3b): os mesmos valores do grupo "Timelock" de
/// hs/solpbt-core/test/Main.hs.
contract ExamplesF3bTimelockTest is Base {
    Timelock internal t;
    address internal constant alice = address(0xA11CE);
    address internal constant bob = address(0xB0B);
    address internal constant carol = address(0xCA201);

    bytes32 internal constant DEPOSITED = keccak256("Deposited(address,uint256,uint256)");
    bytes32 internal constant WITHDRAWN = keccak256("Withdrawn(address,uint256)");

    function setUp() public {
        vm.prank(alice);
        t = new Timelock(100);
    }

    function asBob(bytes memory callData) internal returns (bool ok, bytes memory ret) {
        vm.prank(bob);
        (ok, ret) = address(t).call(callData);
    }

    function test_timelockCtorModifier() public {
        require(t.owner() == alice && t.delay() == 100, "initializer, then modifier, then body");
        try new Timelock(2000000) returns (Timelock) {
            revert("expected revert");
        } catch (bytes memory data) {
            require(same(data, errorData("delay")), "validDelay on the constructor");
        }
    }

    function test_timelockSkipZero() public {
        vm.recordLogs();
        (bool ok, bytes memory ret) = asBob(abi.encodeCall(t.deposit, (0)));
        require(ok && same(ret, abi.encode(uint256(0))), "body skipped, default return");
        require(vm.getRecordedLogs().length == 0, "no event");
        require(t.ops() == 0 && t.total() == 0, "counted did not run");
    }

    function test_timelockDeposit() public {
        vm.recordLogs();
        (bool ok, bytes memory ret) = asBob(abi.encodeCall(t.deposit, (50)));
        require(ok && same(ret, abi.encode(uint256(101))), "unlock = timestamp + delay");
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1 && logs[0].topics[0] == DEPOSITED, "Deposited");
        require(logs[0].topics[1] == bytes32(uint256(uint160(bob))), "indexed who");
        require(same(logs[0].data, abi.encode(uint256(50), uint256(101))), "event data");
        require(t.balances(bob) == 50 && t.total() == 50 && t.ops() == 1, "state");
        require(t.unlockAt(bob) == 101, "unlockAt");
    }

    function test_timelockWithdrawEarlyReturn() public {
        vm.prank(carol);
        (bool ok, bytes memory ret) = address(t).call(abi.encodeCall(t.withdraw, ()));
        require(ok && same(ret, abi.encode(uint256(0))), "return in the body");
        require(t.ops() == 1, "counted runs after the body returns");
    }

    function test_timelockWithdraw() public {
        asBob(abi.encodeCall(t.deposit, (50)));
        (bool ok, bytes memory ret) = asBob(abi.encodeCall(t.withdraw, ()));
        require(!ok && same(ret, abi.encodeWithSelector(Timelock.TooEarly.selector, 1, 101)), "too early");
        require(t.ops() == 1, "reverted call not counted");
        vm.warp(101);
        vm.recordLogs();
        (ok, ret) = asBob(abi.encodeCall(t.withdraw, ()));
        require(ok && same(ret, abi.encode(uint256(50))), "withdrawn");
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1 && logs[0].topics[0] == WITHDRAWN, "Withdrawn");
        require(same(logs[0].data, abi.encode(uint256(50))), "event data");
        require(t.balances(bob) == 0 && t.total() == 0 && t.ops() == 2, "state");
        // A trava foi desligada: um segundo depósito passa.
        (ok, ret) = asBob(abi.encodeCall(t.deposit, (7)));
        require(ok && same(ret, abi.encode(uint256(201))) && t.total() == 7, "lock released");
    }

    function test_timelockOwnerGuards() public {
        (bool ok, bytes memory ret) = asBob(abi.encodeCall(t.setPaused, (true)));
        require(!ok && same(ret, abi.encodeWithSelector(Timelock.NotOwner.selector, bob)), "NotOwner");
        vm.prank(alice);
        t.setPaused(true);
        (ok, ret) = asBob(abi.encodeCall(t.deposit, (5)));
        require(!ok && same(ret, abi.encodeWithSelector(Timelock.Paused.selector)), "Paused");
        vm.prank(alice);
        (ok, ret) = address(t).call(abi.encodeCall(t.setDelay, (2000000)));
        require(!ok && same(ret, errorData("delay")), "validDelay reads the argument");
        vm.prank(alice);
        t.setDelay(7);
        require(t.delay() == 7, "delay");
    }
}

/// examples/Crowdfund.sol (incremento 7 da F3b): os mesmos valores do grupo "Crowdfund" de
/// hs/solpbt-core/test/Main.hs.
contract ExamplesF3bCrowdfundTest is Base {
    Crowdfund internal c;
    address internal constant alice = address(0xA11CE);
    address internal constant bob = address(0xB0B);
    address internal constant carol = address(0xCA201);

    bytes32 internal constant CONTRIBUTED = keccak256("Contributed(address,uint256,uint256)");

    function setUp() public {
        vm.deal(alice, 1000);
        vm.deal(bob, 1000);
        vm.prank(alice);
        c = new Crowdfund{value: 7}(payable(carol), 100, 50);
    }

    function pay(address from, uint256 value, bytes memory callData) internal returns (bool, bytes memory) {
        vm.prank(from);
        return address(c).call{value: value}(callData);
    }

    function test_crowdfundDeploy() public view {
        require(c.seed() == 7 && address(c).balance == 7, "payable constructor");
        require(alice.balance == 993, "deployer debited");
        require(c.beneficiary() == carol && c.goal() == 100 && c.deadline() == 51, "immutables");
        require(c.held() == 7, "address(this).balance");
        require(c.status() == 1, "open");
    }

    function test_crowdfundContribute() public {
        vm.recordLogs();
        (bool ok, bytes memory ret) = pay(bob, 30, abi.encodeCall(c.contribute, ()));
        require(ok && same(ret, abi.encode(uint256(30))), "contribute");
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1 && logs[0].topics[0] == CONTRIBUTED, "event");
        require(logs[0].topics[1] == bytes32(uint256(uint160(bob))), "indexed who");
        require(same(logs[0].data, abi.encode(uint256(30), uint256(30))), "event data");
        require(c.contributions(bob) == 30 && c.raised() == 30, "credited");
        require(address(c).balance == 37 && bob.balance == 970, "balances");
        require(c.balanceOf(bob) == 970 && c.balanceOf(address(c)) == 37, "balanceOf");
    }

    function test_crowdfundTooSmall() public {
        (bool ok, bytes memory ret) = pay(bob, 9, abi.encodeCall(c.contribute, ()));
        require(!ok && same(ret, abi.encodeWithSelector(Crowdfund.TooSmall.selector, 9, 10)), "TooSmall");
        require(bob.balance == 1000 && address(c).balance == 7, "value refunded");
    }

    function test_crowdfundContributeFor() public {
        (bool ok,) = pay(bob, 60, abi.encodeCall(c.contributeFor, (carol)));
        require(ok, "contributeFor");
        require(c.contributions(carol) == 60 && c.contributions(bob) == 0, "credited to who");
        (ok,) = pay(alice, 40, abi.encodeCall(c.contribute, ()));
        require(ok && c.reached() && c.status() == 2, "goal reached");
        require(address(c).balance == 107, "balance = seed + raised");
    }

    function test_crowdfundNonPayable() public {
        (bool ok, bytes memory ret) = pay(bob, 1, abi.encodeCall(c.reached, ()));
        require(!ok && ret.length == 0, "view function is not payable");
        (ok, ret) = pay(bob, 1, abi.encodeCall(c.goal, ()));
        require(!ok && ret.length == 0, "getter is not payable");
        require(bob.balance == 1000, "not transferred");
    }

    function test_crowdfundClosed() public {
        vm.warp(51);
        (bool ok, bytes memory ret) = pay(bob, 30, abi.encodeCall(c.contribute, ()));
        require(!ok && same(ret, abi.encodeWithSelector(Crowdfund.Closed.selector, 51, 51)), "Closed");
        require(c.status() == 0, "closed");
    }

    function test_crowdfundAddresses() public {
        require(c.isBeneficiary(carol) && !c.isBeneficiary(bob), "address payable == address");
        vm.prank(bob);
        require(c.payee() == bob, "payable(msg.sender)");
    }
}

/// O Vault com a ordem trocada (paga antes de debitar), a variante que o motor PBT testa.
contract VaultReentrant {
    mapping(address => uint256) public balances;
    uint256 public totalDeposits;

    error Insufficient(uint256 balance, uint256 amount);

    event Withdrawn(address indexed who, uint256 amount);

    function deposit() external payable {
        balances[msg.sender] += msg.value;
        totalDeposits += msg.value;
    }

    function withdraw(uint256 amount) external {
        uint256 b = balances[msg.sender];
        if (b < amount) revert Insufficient(b, amount);
        IReceiver(msg.sender).onWithdraw{value: amount}(amount);
        balances[msg.sender] = b - amount;
        totalDeposits -= amount;
        emit Withdrawn(msg.sender, amount);
    }
}

/// Resultados de hs/solpbt-core/test (vaultTests) e o contraexemplo de hs/solpbt-pbt/test.
contract ExamplesF3bVaultTest is Base {
    Vault internal v;
    Saver internal s;
    Attacker internal t;
    address internal constant alice = address(0xA11CE);
    address internal constant bob = address(0xB0B);

    bytes32 internal constant WITHDRAWN = keccak256("Withdrawn(address,uint256)");

    function setUp() public {
        vm.deal(alice, 1000);
        vm.deal(bob, 1000);
        v = new Vault();
        s = new Saver(v);
        t = new Attacker(v);
        vm.prank(alice);
        s.save{value: 100}();
    }

    function test_vaultDeploy() public view {
        require(address(s.vault()) == address(v) && address(t.vault()) == address(v), "immutables");
        require(v.balances(address(s)) == 100 && v.totalDeposits() == 100, "deposit");
        require(address(v).balance == 100 && alice.balance == 900 && address(s).balance == 0, "ether");
    }

    function test_vaultTake() public {
        vm.recordLogs();
        vm.prank(alice);
        s.take(30);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1 && logs[0].topics[0] == WITHDRAWN, "event");
        require(logs[0].topics[1] == bytes32(uint256(uint160(address(s)))), "indexed who");
        require(same(logs[0].data, abi.encode(uint256(30))), "event data");
        require(s.received() == 30 && v.balances(address(s)) == 70, "paid");
        require(address(s).balance == 30 && address(v).balance == 70, "ether");
        require(s.saved() == 70 && s.savedViaThis() == 70, "getter via interface and this.f()");
    }

    function test_vaultBubbling() public {
        expectRevert(address(s), abi.encodeCall(s.take, (101)),
            abi.encodeWithSelector(Vault.Insufficient.selector, 100, 101));
    }

    function test_vaultFromEoa() public {
        vm.prank(alice);
        (bool ok, bytes memory ret) = address(v).call(abi.encodeCall(v.withdraw, (0)));
        require(!ok && ret.length == 0, "hook without code");
    }

    function test_vaultReentrancyReverts() public {
        vm.prank(bob);
        (bool ok, bytes memory ret) = address(t).call{value: 10}(abi.encodeCall(t.attack, ()));
        require(!ok && same(ret, abi.encodeWithSelector(Vault.Insufficient.selector, 0, 10)), "bubbled");
        require(bob.balance == 1000 && t.stolen() == 0 && address(v).balance == 100, "unchanged");
    }

    function test_vaultReentrancyZero() public {
        vm.recordLogs();
        vm.prank(bob);
        t.attack();
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 2, "two withdrawals");
        require(logs[0].topics[1] == bytes32(uint256(uint160(address(t)))), "inner first");
        require(t.reentries() == 1, "reentered once");
    }

    /// O contraexemplo do motor PBT: um depósito de 1 wei e attack{value: 1} quebram
    /// "soma dos saldos = totalDeposits" na variante com a ordem trocada.
    function test_vaultReentrantCounterexample() public {
        VaultReentrant r = new VaultReentrant();
        Attacker a = new Attacker(Vault(address(r)));
        vm.prank(bob);
        r.deposit{value: 1}();
        vm.prank(alice);
        a.attack{value: 1}();
        require(a.stolen() == 2, "paid twice");
        require(r.balances(bob) == 1 && r.balances(address(a)) == 0, "balances");
        require(r.totalDeposits() == 0, "total decreased twice");
        require(address(r).balance == r.totalDeposits(), "ether matches total");
    }
}

/// O contraexemplo do motor PBT para o banco vulnerável de examples/Bank.sol (ADR 0019): um
/// depósito de 1 wei e attack{value: 1} deixam o banco com menos ether que a soma dos saldos.
contract ExamplesF3bBankTest is Base {
    address internal constant alice = address(0xA11CE);
    address internal constant bob = address(0xB0B);

    function test_bankReentrantCounterexample() public {
        vm.deal(alice, 10);
        vm.deal(bob, 10);
        VulnerableBank b = new VulnerableBank();
        BankAttacker k = new BankAttacker(IBank(address(b)));
        vm.prank(bob);
        b.deposit{value: 1}();
        vm.prank(alice);
        k.attack{value: 1}();
        require(k.reentries() == 1, "reentered once");
        require(address(k).balance == 2, "paid twice");
        require(address(b).balance == 0, "bank emptied");
        require(b.balances(bob) == 1 && b.balances(address(k)) == 0, "records");
        require(address(b).balance < b.balances(bob), "invariant broken");
    }
}
