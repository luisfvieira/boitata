// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base, Vm} from "./Base.sol";
import {CoinFlip} from "examples/CoinFlip.sol";

/// Confirma no EVM os resultados que os testes Haskell do grupo "CoinFlip" (F11a, ADR 0026)
/// esperam do interpretador extraído para examples/CoinFlip.sol, com os mesmos valores.
contract ExamplesF11CoinFlipTest is Base {
    CoinFlip internal c;
    address internal constant alice = address(0xA11CE);
    address internal constant bob = address(0xB0B);
    address internal constant carol = address(0xCA201);

    bytes32 internal constant DOMAIN = 0xb10e2d527612073b26eecdfd717e6a320cf44b4afac2b0732d9fcbe2b7fa0cf6;
    bytes32 internal constant SALT_A = bytes32(uint256(0x5a17a));
    bytes32 internal constant SALT_B = bytes32(uint256(0x5a17b));
    bytes32 internal constant COMMIT_A = 0x4760c31b285f2e7091d5e1b0464673d25ee380eeb71c8dbdd7a3f8540af983a7;
    bytes32 internal constant COMMIT_B = 0xc7319d566f23473af7265c1410843137dd0211f69bae18d3c395d1dc18e972c1;
    bytes32 internal constant COMMIT_B12 = 0x3f533d7c508d615deaaa485c4542acea7093270ac788b8747a6214bcb7451336;

    bytes32 internal constant COMMITTED = keccak256("Committed(address,bytes32)");
    bytes32 internal constant REVEALED = keccak256("Revealed(address,uint256)");

    function setUp() public {
        vm.prank(carol);
        c = new CoinFlip(alice, bob);
    }

    function from(address who, bytes memory callData) internal returns (bool, bytes memory) {
        vm.prank(who);
        return address(c).call(callData);
    }

    function test_coinFlipDomain() public view {
        require(c.DOMAIN() == DOMAIN, "DOMAIN");
    }

    function test_coinFlipCommitmentOf() public view {
        require(c.commitmentOf(7, SALT_A, alice) == COMMIT_A, "commitA");
        require(c.commitmentOf(11, SALT_B, bob) == COMMIT_B, "commitB");
        require(c.commitmentOf(12, SALT_B, bob) == COMMIT_B12, "commitB12");
    }

    function test_coinFlipCommitReveal() public {
        vm.recordLogs();
        (bool ok,) = from(alice, abi.encodeCall(c.commit, (COMMIT_A)));
        require(ok, "commit");
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1 && logs[0].topics[0] == COMMITTED, "Committed");
        require(logs[0].topics[1] == bytes32(uint256(uint160(alice))), "Committed who");
        require(abi.decode(logs[0].data, (bytes32)) == COMMIT_A, "Committed data");
        (ok,) = from(alice, abi.encodeCall(c.reveal, (7, SALT_A)));
        require(ok, "reveal");
        logs = vm.getRecordedLogs();
        require(logs.length == 1 && logs[0].topics[0] == REVEALED, "Revealed");
        require(abi.decode(logs[0].data, (uint256)) == 7, "Revealed data");
        require(c.secrets(alice) == 7 && c.revealed(alice), "state");
        expectRevert(address(c), abi.encodeCall(c.winner, ()), abi.encodeWithSignature("Pending()"));
    }

    function test_coinFlipBadReveal() public {
        (bool ok,) = from(alice, abi.encodeCall(c.commit, (COMMIT_A)));
        require(ok, "commit");
        bytes memory ret;
        (ok, ret) = from(alice, abi.encodeCall(c.reveal, (7, SALT_B)));
        require(!ok && keccak256(ret) == keccak256(abi.encodeWithSignature("BadReveal(address)", alice)),
            "wrong salt");
        (ok, ret) = from(bob, abi.encodeCall(c.reveal, (7, SALT_A)));
        require(!ok && keccak256(ret) == keccak256(abi.encodeWithSignature("BadReveal(address)", bob)),
            "other address");
        (ok, ret) = from(alice, abi.encodeCall(c.commit, (COMMIT_A)));
        require(!ok && keccak256(ret) == keccak256(errorData("already committed")), "twice");
        (ok, ret) = from(carol, abi.encodeCall(c.commit, (COMMIT_A)));
        require(!ok && keccak256(ret) == keccak256(abi.encodeWithSignature("NotPlayer(address)", carol)),
            "not a player");
    }

    function play(uint256 secretB, bytes32 commitB) internal {
        bool ok;
        (ok,) = from(alice, abi.encodeCall(c.commit, (COMMIT_A)));
        require(ok, "commit alice");
        (ok,) = from(bob, abi.encodeCall(c.commit, (commitB)));
        require(ok, "commit bob");
        (ok,) = from(alice, abi.encodeCall(c.reveal, (7, SALT_A)));
        require(ok, "reveal alice");
        (ok,) = from(bob, abi.encodeCall(c.reveal, (secretB, SALT_B)));
        require(ok, "reveal bob");
    }

    function test_coinFlipWinnerAlice() public {
        play(11, COMMIT_B);
        require(c.winner() == alice, "alice");
    }

    function test_coinFlipWinnerBob() public {
        play(12, COMMIT_B12);
        require(c.winner() == bob, "bob");
    }
}
