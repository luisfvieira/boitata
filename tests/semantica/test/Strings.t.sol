// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base, Vm} from "./Base.sol";

/// string (F13a, ADR 0031). O alvo está no MiniSol; os mesmos fatos são conferidos no
/// interpretador pelo grupo "string: fatos de execução" de hs/solpbt-core/test.
contract StringTarget {
    struct Item {
        string label;
        uint256 qty;
    }

    string public g = "x";
    string public h;
    Item public item;
    string[] public list;
    mapping(string => uint256) public byKey;

    event Tagged(string indexed tag, string note);

    /// Uma local em memória é uma cópia: mudar a variável de estado depois não a altera.
    function copyOnAssign() external returns (string memory) {
        string memory m = g;
        g = "y";
        return m;
    }

    /// Cópia de storage para storage e de um campo de struct para a memória.
    function storageCopies() external returns (string memory) {
        h = g;
        g = "z";
        item.label = h;
        Item memory it = item;
        item.label = "w";
        return it.label;
    }

    function deleteString() external returns (string memory) {
        g = "abc";
        delete g;
        item.label = "lbl";
        delete item;
        return g;
    }

    /// `pop` apaga o elemento inteiro, mesmo uma string longa (mais de 31 bytes).
    function popClears() external returns (string memory) {
        list.push("uma string longa, com mais de trinta e dois bytes");
        list.pop();
        list.push();
        return list[0];
    }

    function keys() external returns (uint256) {
        byKey["a"] = 1;
        byKey["a\x00"] = 2;
        byKey[""] = 3;
        return byKey["a"] * 100 + byKey["a\x00"] * 10 + byKey[""];
    }

    function bytesFromLiteral() external pure returns (bytes4) {
        bytes4 b = "ab";
        return b;
    }

    function echo(string memory s) external pure returns (string memory) {
        return s;
    }

    function fail(string memory reason) external pure {
        revert(reason);
    }

    function catchReason(string memory reason) external view returns (string memory) {
        try this.fail(reason) {
            return "";
        } catch Error(string memory why) {
            return why;
        }
    }

    function bad() internal pure returns (string memory) {
        revert("message evaluated");
    }

    /// A mensagem de `require` é avaliada mesmo quando a condição é verdadeira.
    function requireEvaluatesMessage() external pure {
        require(true, bad());
    }

    function tag(string memory t, string memory note) external {
        emit Tagged(t, note);
    }
}

contract StringsTest is Base {
    StringTarget internal t;

    function setUp() public {
        t = new StringTarget();
    }

    function eq(string memory a, string memory b) internal pure returns (bool) {
        return keccak256(bytes(a)) == keccak256(bytes(b));
    }

    function test_stringCopyOnAssign() public {
        require(eq(t.copyOnAssign(), "x"), "copy");
        require(eq(t.g(), "y"), "state");
    }

    function test_stringStorageCopies() public {
        require(eq(t.storageCopies(), "x"), "memory copy");
        require(eq(t.h(), "x") && eq(t.g(), "z"), "storage copy");
        (string memory label,) = t.item();
        require(eq(label, "w"), "item");
    }

    function test_deleteString() public {
        require(eq(t.deleteString(), ""), "delete");
        (string memory label, uint256 qty) = t.item();
        require(eq(label, "") && qty == 0, "delete struct");
    }

    function test_popClearsString() public {
        require(eq(t.popClears(), ""), "pop clears");
    }

    function test_stringKeys() public {
        require(t.keys() == 123, "distinct keys");
        require(t.byKey("a") == 1 && t.byKey("a\x00") == 2 && t.byKey("") == 3, "getter");
    }

    function test_bytesFromStringLiteral() public view {
        require(t.bytesFromLiteral() == bytes4(0x61620000), "left aligned");
    }

    /// A ABI não valida UTF-8: bytes inválidos passam e voltam.
    function test_invalidUtf8Argument() public view {
        bytes memory raw = hex"ff00e0";
        require(keccak256(bytes(t.echo(string(raw)))) == keccak256(raw), "echo");
    }

    function test_revertReasonVariable() public {
        expectRevert(address(t), abi.encodeCall(t.fail, (unicode"motivo é")), errorData(unicode"motivo é"));
    }

    function test_catchErrorReason() public view {
        require(eq(t.catchReason("why"), "why"), "bound");
    }

    function test_requireEvaluatesMessage() public {
        expectRevert(address(t), abi.encodeCall(t.requireEvaluatesMessage, ()), errorData("message evaluated"));
    }

    /// Um parâmetro `string indexed` vira o keccak256 dos bytes; os demais vão nos dados.
    function test_indexedStringTopic() public {
        vm.recordLogs();
        t.tag("abc", "note");
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1 && logs[0].topics[0] == keccak256("Tagged(string,string)"), "event");
        require(logs[0].topics[1] == keccak256("abc"), "topic");
        require(same(logs[0].data, abi.encode("note")), "data");
    }

    function test_stringGetterOutOfRange() public {
        expectRevert(address(t), abi.encodeCall(t.list, (0)), "");
    }
}
