// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base, Vm} from "./Base.sol";
import {Profiles, Prober} from "examples/Profiles.sol";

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
