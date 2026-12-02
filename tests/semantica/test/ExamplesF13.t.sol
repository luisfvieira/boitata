// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base, Vm} from "./Base.sol";
import {Profiles, Prober} from "examples/Profiles.sol";
import {Pool, Router, PoolTest} from "examples/Pool.sol";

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
