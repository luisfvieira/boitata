// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base, Vm} from "./Base.sol";

/// Declarações de nível de arquivo e nomes qualificados (F13c, ADR 0033), no MiniSol. Os mesmos
/// fatos são conferidos no interpretador pelo grupo "nível de arquivo: fatos de execução" de
/// hs/solpbt-core/test.
error Denied(uint256 code);

interface IFacts {
    enum Kind { A, B }

    event Seen(uint256 indexed id, uint8 n);

    error Missing(uint256 id);

    function kind() external view returns (Kind);
}

/// Devolve um `uint8` qualquer com a assinatura de `IFacts.kind()`.
contract WideKind {
    uint8 public k;

    function setK(uint8 v) external {
        k = v;
    }

    function kind() external view returns (uint8) {
        return k;
    }
}

contract FileLevelTarget {
    error Missing(address who);

    /// Um erro qualificado, um de nível de arquivo e um do contrato com o mesmo nome simples.
    function revertQualified(uint256 id) external pure {
        revert IFacts.Missing(id);
    }

    function requireQualified(uint256 id) external pure {
        require(id == 0, IFacts.Missing(id));
    }

    function revertFile(uint256 c) external pure {
        revert Denied(c);
    }

    function revertOwn() external view {
        revert Missing(msg.sender);
    }

    function emitQualified(uint256 id) external {
        emit IFacts.Seen(id, 7);
    }

    /// O enum de outro contrato decodificado no retorno de uma chamada externa.
    function readKind(IFacts w) external view returns (uint256) {
        return uint256(w.kind());
    }
}

contract FileLevelTest is Base {
    FileLevelTarget internal t;

    function setUp() public {
        t = new FileLevelTarget();
    }

    // A assinatura de um erro qualificado ou de nível de arquivo usa o nome simples: o seletor de
    // `IFacts.Missing(uint256)` é o de `Missing(uint256)`, diferente do `Missing(address)` do
    // contrato.
    function test_qualifiedErrorSelector() public {
        expectRevert(address(t), abi.encodeCall(t.revertQualified, (5)),
            abi.encodeWithSignature("Missing(uint256)", uint256(5)));
        expectRevert(address(t), abi.encodeCall(t.requireQualified, (6)),
            abi.encodeWithSignature("Missing(uint256)", uint256(6)));
        expectRevert(address(t), abi.encodeCall(t.revertFile, (7)),
            abi.encodeWithSignature("Denied(uint256)", uint256(7)));
        expectRevert(address(t), abi.encodeCall(t.revertOwn, ()),
            abi.encodeWithSignature("Missing(address)", address(this)));
    }

    // O primeiro tópico de um evento qualificado é o hash da assinatura com o nome simples.
    function test_qualifiedEventTopic() public {
        vm.recordLogs();
        t.emitQualified(9);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1 && logs[0].topics.length == 2, "one event, one indexed topic");
        require(logs[0].topics[0] == keccak256("Seen(uint256,uint8)"), "simple name in the signature");
        require(logs[0].topics[1] == bytes32(uint256(9)), "indexed id");
        require(keccak256(logs[0].data) == keccak256(abi.encode(uint8(7))), "data");
    }

    // Um retorno de enum de outro contrato que não representa um membro reverte sem dados no
    // chamador.
    function test_enumReturnDecoding() public {
        WideKind w = new WideKind();
        w.setK(1);
        expectReturn(address(t), abi.encodeCall(t.readKind, (IFacts(address(w)))), abi.encode(uint256(1)));
        w.setK(2);
        expectRevert(address(t), abi.encodeCall(t.readKind, (IFacts(address(w)))), "");
    }
}
