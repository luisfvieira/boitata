// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base, Vm} from "./Base.sol";
import {Profiles, Prober} from "examples/Profiles.sol";
import {Pool, Router, PoolTest} from "examples/Pool.sol";
import {Book, Trader, BookTest, IBook, Offer, Side} from "examples/Market.sol";
import {Ring, Watcher, RingTest} from "examples/Ring.sol";

/// Confirma no EVM os resultados que os testes Haskell do grupo "Profiles" (F13a, ADR 0031)
/// esperam do interpretador extraído para examples/Profiles.sol, com os mesmos valores.
contract ExamplesF13ProfilesTest is Base {
    Profiles internal p;
    Prober internal pr;
    address internal constant alice = address(0xA11CE);
    address internal constant bob = address(0xB0B);
    address internal constant carol = address(0xCA201);

    bytes32 internal constant REGISTERED = keccak256("Registered(address,string,string)");

    function setUp() public {
        vm.prank(carol);
        p = new Profiles();
        vm.prank(carol);
        pr = new Prober(p);
    }

    function from(address who, bytes memory callData) internal returns (bool, bytes memory) {
        vm.prank(who);
        return address(p).call(callData);
    }

    function eq(string memory a, string memory b) internal pure returns (bool) {
        return keccak256(bytes(a)) == keccak256(bytes(b));
    }

    function register(address who, string memory name, string memory bio) internal {
        (bool ok,) = from(who, abi.encodeCall(p.register, (name, bio)));
        require(ok, "register");
    }

    function profileIs(address who, string memory name, string memory bio, uint32 updates)
        internal view returns (bool)
    {
        (string memory n, string memory b, uint32 u) = p.profiles(who);
        return eq(n, name) && eq(b, bio) && u == updates;
    }

    function test_profilesInitial() public view {
        require(eq(p.VERSION(), "profiles-1"), "VERSION");
        require(eq(p.lastName(), ""), "lastName");
        require(p.count() == 0, "count");
        require(p.ownerOf("") == address(0), "ownerOf empty");
        require(profileIs(alice, "", "", 0), "profile");
    }

    function test_profilesRegister() public {
        vm.recordLogs();
        register(alice, "alice", unicode"olá");
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1 && logs[0].topics[0] == REGISTERED, "Registered");
        require(logs[0].topics[1] == bytes32(uint256(uint160(alice))), "Registered who");
        require(logs[0].topics[2] == keccak256(bytes("alice")), "Registered indexed name");
        require(same(logs[0].data, abi.encode(unicode"olá")), "Registered data");
        require(p.ownerOf("alice") == alice, "ownerOf");
        require(eq(p.nameOf(alice), "alice"), "nameOf");
        require(profileIs(alice, "alice", unicode"olá", 1), "profiles");
        require(eq(p.names(0), "alice"), "names");
        require(eq(p.lastName(), "alice"), "lastName");
    }

    function test_profilesNameTaken() public {
        register(alice, "alice", "");
        (bool ok, bytes memory ret) = from(bob, abi.encodeCall(p.register, ("alice", "x")));
        require(!ok && same(ret, abi.encodeWithSignature("NameTaken(string,address)", "alice", alice)),
            "NameTaken");
    }

    function test_profilesRenameAndClear() public {
        register(alice, "a", "1");
        register(alice, "b", "2");
        require(p.ownerOf("a") == address(0), "old name released");
        require(p.ownerOf("b") == alice, "new name");
        require(profileIs(alice, "b", "2", 2), "profiles");
        require(p.count() == 2, "count");
        (bool ok,) = from(alice, abi.encodeCall(p.clear, ()));
        require(ok, "clear");
        require(p.ownerOf("b") == address(0), "cleared name");
        require(profileIs(alice, "", "", 0), "deleted profile");
        require(eq(p.names(1), "b"), "names");
    }

    function test_profilesMessages() public {
        expectRevert(address(p), abi.encodeCall(p.check, (alice, "sem perfil")), errorData("sem perfil"));
        register(alice, "alice", "");
        expectReturn(address(p), abi.encodeCall(p.check, (alice, "sem perfil")), "");
        expectRevert(address(p), abi.encodeCall(p.fail, (unicode"erro é")), errorData(unicode"erro é"));
    }

    function test_profilesCatchErrorBinding() public {
        require(eq(pr.lastError(), ""), "lastError");
        pr.probe(unicode"erro é");
        require(eq(pr.lastError(), unicode"erro é"), "lastError bound");
    }

    /// A ABI não valida UTF-8: uma string com bytes inválidos é aceita como argumento e devolvida.
    function test_profilesInvalidUtf8() public {
        bytes memory rawBytes = hex"ff0061";
        string memory raw = string(rawBytes);
        register(alice, raw, raw);
        require(p.ownerOf(raw) == alice, "ownerOf raw");
        require(same(bytes(p.nameOf(alice)), rawBytes), "nameOf raw");
    }
}

/// Confirma no EVM os resultados que os testes Haskell do grupo "Pool" (F13b, ADR 0032)
/// esperam do interpretador extraído para examples/Pool.sol, com os mesmos valores.
contract ExamplesF13PoolTest is Base {
    Pool internal p;
    Router internal r;
    PoolTest internal t;
    address internal constant alice = address(0xA11CE);
    address internal constant bob = address(0xB0B);
    address internal constant carol = address(0xCA201);

    function setUp() public {
        vm.prank(carol);
        p = new Pool();
        vm.prank(carol);
        r = new Router(p);
        vm.prank(carol);
        t = new PoolTest(p);
    }

    function reservesAre(uint112 a, uint112 b, uint32 ts) internal view returns (bool) {
        (uint112 ra, uint112 rb, uint32 rt) = p.getReserves();
        return ra == a && rb == b && rt == ts;
    }

    function deposited() internal {
        vm.warp(1000);
        vm.prank(alice);
        p.deposit(1000, 2000);
    }

    function test_poolInitial() public {
        require(reservesAre(0, 0, 0), "reserves");
        expectRevert(address(p), abi.encodeCall(p.quote, (100, true)), abi.encodeWithSignature("Empty()"));
        expectRevert(address(p), abi.encodeCall(p.swap, (1, true)), abi.encodeWithSignature("Empty()"));
        require(r.reservesSum() == 0, "reservesSum");
        require(r.sharesOf(alice) == 0, "sharesOf");
    }

    function test_poolDeposit() public {
        vm.warp(1000);
        vm.prank(alice);
        require(p.deposit(1000, 2000) == 3000, "minted");
        require(reservesAre(1000, 2000, 1000), "reserves");
        require(p.kLast() == 2000000, "kLast");
        (uint256 shares, uint32 since) = p.positions(alice);
        require(shares == 3000 && since == 1000, "position");
        require(p.totalShares() == 3000, "totalShares");
        require(r.sharesOf(alice) == 3000, "sharesOf");
    }

    function test_poolQuote() public {
        deposited();
        (uint256 out1, uint256 fee1) = p.quote(100, true);
        require(out1 == 181 && fee1 == 0, "quote a->b");
        (uint256 out2, uint256 fee2) = p.quote(1000, false);
        require(out2 == 332 && fee2 == 3, "quote b->a");
    }

    function test_poolSwaps() public {
        deposited();
        vm.warp(2000);
        vm.recordLogs();
        vm.prank(bob);
        require(p.swap(100, true) == 181, "swap a->b");
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1 && logs[0].topics[0] == keccak256("Swapped(address,uint256,uint256,bool)"), "event");
        require(logs[0].topics[1] == bytes32(uint256(uint160(bob))), "who");
        require(same(logs[0].data, abi.encode(uint256(100), uint256(181), true)), "data");
        require(reservesAre(1100, 1819, 2000), "reserves 1");
        vm.prank(bob);
        require(p.swap(1000, false) == 389, "swap b->a");
        require(reservesAre(711, 2819, 2000), "reserves 2");
        require(t.invariant_kNeverDecreases(), "invariant");
    }

    function test_poolRouter() public {
        deposited();
        vm.warp(2000);
        vm.prank(bob);
        p.swap(100, true);
        vm.prank(alice);
        require(r.preview(100, true) == 151, "preview");
        require(r.lastOut() == 151 && r.lastFee() == 0, "state targets");
        require(r.reservesSum() == 2919, "reservesSum");
    }

    function test_poolTooLarge() public {
        deposited();
        expectRevert(address(p), abi.encodeCall(p.swap, (2 ** 112, true)),
            abi.encodeWithSignature("TooLarge(uint256)", 2 ** 112));
        expectRevert(address(p), abi.encodeCall(p.swap, (2 ** 112 - 1, true)),
            abi.encodeWithSignature("TooLarge(uint256)", 1000 + 2 ** 112 - 1));
    }
}

/// Confirma no EVM os resultados que os testes Haskell do grupo "Market" (F13c, ADR 0033)
/// esperam do interpretador extraído para examples/Market.sol, com os mesmos valores.
contract ExamplesF13MarketTest is Base {
    Book internal b;
    Trader internal tr;
    BookTest internal t;
    address internal constant alice = address(0xA11CE);
    address internal constant bob = address(0xB0B);
    address internal constant carol = address(0xCA201);

    function setUp() public {
        vm.prank(carol);
        b = new Book();
        vm.prank(carol);
        tr = new Trader(IBook(address(b)));
        vm.prank(carol);
        t = new BookTest(b);
    }

    function totals(uint256 buy, uint256 sell, uint256 posted, uint256 cancelled) internal view returns (bool) {
        return b.openBuy() == buy && b.openSell() == sell && b.posted() == posted && b.cancelled() == cancelled;
    }

    function test_marketInitial() public {
        require(b.count() == 0 && totals(0, 0, 0, 0), "totals");
        expectReturn(address(b), abi.encodeCall(b.offerOf, (0)), abi.encode(address(0), uint8(0), uint64(0), uint64(0)));
        require(tr.sideOf(0) == Side.Buy, "sideOf");
        require(t.invariant_conservation(), "invariant");
    }

    function test_marketPost() public {
        vm.recordLogs();
        vm.prank(alice);
        require(b.post(Offer(alice, Side.Sell, 5, 100)) == 0, "id");
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1 && logs[0].topics[0] == keccak256("Posted(uint256,address,uint8,uint64)"), "event");
        require(logs[0].topics[1] == bytes32(0) && logs[0].topics[2] == bytes32(uint256(uint160(alice))), "topics");
        require(same(logs[0].data, abi.encode(uint8(1), uint64(5))), "data");
        require(b.count() == 1 && totals(0, 5, 5, 0), "totals");
        expectReturn(address(b), abi.encodeCall(b.offers, (0)), abi.encode(alice, uint8(1), uint64(5), uint64(100)));
        vm.prank(bob);
        expectRevert(address(b), abi.encodeCall(b.post, (Offer(alice, Side.Buy, 1, 1))),
            abi.encodeWithSignature("NotMaker(uint256,address)", uint256(1), bob));
        vm.prank(alice);
        expectRevert(address(b), abi.encodeCall(b.post, (Offer(alice, Side.Buy, 0, 1))), errorData("empty offer"));
    }

    function test_marketTrader() public {
        require(tr.buy(7, 30) == 0, "buy");
        require(tr.sell(3, 50) == 1, "sell");
        require(tr.sideOf(0) == Side.Buy && tr.sideOf(1) == Side.Sell, "sides");
        require(tr.value(0) == 210 && tr.value(1) == 150, "values");
        require(tr.lastId() == 1, "lastId");
        require(totals(7, 3, 10, 0), "totals");
    }

    function test_marketCancel() public {
        tr.buy(7, 30);
        tr.sell(3, 50);
        tr.cancelLast();
        require(totals(7, 0, 10, 3), "totals");
        expectRevert(address(tr), abi.encodeCall(tr.cancelLast, ()),
            abi.encodeWithSignature("NotMaker(uint256,address)", uint256(1), address(tr)));
        vm.prank(alice);
        expectRevert(address(b), abi.encodeCall(b.cancel, (0)),
            abi.encodeWithSignature("NotMaker(uint256,address)", uint256(0), alice));
        require(t.invariant_conservation(), "invariant");
    }
}

/// Confirma no EVM os resultados que os testes Haskell do grupo "Ring" (F13d, ADR 0034) esperam
/// do interpretador extraído para examples/Ring.sol, com os mesmos valores.
contract ExamplesF13RingTest is Base {
    Watcher internal w;
    Ring internal r;
    RingTest internal t;
    address internal constant carol = address(0xCA201);

    function setUp() public {
        vm.prank(carol);
        w = new Watcher();
        vm.prank(carol);
        r = new Ring(address(w));
        vm.prank(carol);
        t = new RingTest(r);
    }

    function test_ringInitial() public {
        require(r.count() == 0 && r.pushes() == 0 && !r.notified(), "state");
        expectRevert(address(r), abi.encodeCall(r.average, ()), abi.encodeWithSignature("Empty()"));
        expectReturn(address(r), abi.encodeCall(r.snapshot, ()), abi.encode([uint64(0), 0, 0, 0]));
        require(r.tagWidth() == 4 && r.tag() == bytes4(0x52494e47), "tag");
        require(t.invariant_countFollowsPushes(), "invariant");
    }

    function test_ringPush() public {
        r.push(10);
        r.push(20);
        r.push(30);
        require(r.count() == 3 && r.sum() == 60 && r.average() == 20, "window");
        require(r.notified() && w.pings() == 3, "watcher");
        require(r.history(0) == 10 && r.history(2) == 30 && r.history(3) == 0, "history");
        expectReturn(address(r), abi.encodeCall(r.snapshot, ()), abi.encode([uint64(10), 20, 30, 0]));
    }

    function test_ringWraps() public {
        for (uint64 v = 1; v <= 6; v++) {
            r.push(v);
        }
        require(r.count() == 4 && r.sum() == 18 && r.average() == 4, "window");
        require(r.history(5) == 6 && r.history(7) == 0, "history");
        expectReturn(address(r), abi.encodeCall(r.snapshot, ()), abi.encode([uint64(5), 6, 3, 4]));
        require(t.invariant_countFollowsPushes(), "invariant");
    }

    // Um observador sem fallback: a chamada falha e `notified` fica falso.
    function test_ringNotifyFails() public {
        Ring r2 = new Ring(address(t));
        r2.push(1);
        require(!r2.notified() && r2.count() == 1, "notified");
    }
}
