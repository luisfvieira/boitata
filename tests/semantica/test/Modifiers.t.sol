// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";

/// Fatos de execução dos modificadores (F3b, incremento 6). Os de `return` estão em
/// `Control.t.sol` (`test_modifierReturn`).
contract ModifierFacts {
    struct S {
        uint256 x;
    }

    uint256 public s;
    uint256[] public arr;
    S internal rec;
    uint256 public seenInit = 3;
    uint256 public seenByModifier;
    uint256 public count;

    modifier setS(uint256 v) {
        s = v;
        _;
    }

    modifier record(uint256 v) {
        seenByModifier = v;
        _;
    }

    modifier writeMem(uint256[] memory p) {
        p[0] = 11;
        _;
        seenByModifier = p[1];
    }

    modifier touchCopy(uint256[] memory p) {
        p[0] = 99;
        _;
    }

    modifier touchStorage(S storage p) {
        p.x = 42;
        _;
    }

    modifier onlyIf(bool c) {
        if (c) {
            _;
        }
    }

    modifier failAfter() {
        _;
        require(s == 0, "after");
    }

    modifier keepLocal() {
        uint256 z = 7;
        _;
        seenByModifier = z;
    }

    modifier bump() {
        count += 1;
        _;
    }

    constructor() record(seenInit) {}

    /// Os argumentos de um modificador são avaliados na entrada dele, depois do código que o
    /// modificador anterior executou antes do `_`.
    function argsAtEntry() external setS(5) record(s) returns (uint256) {
        return seenByModifier;
    }

    /// Um argumento pode ler um retorno nomeado; na entrada ele ainda tem o valor padrão.
    function argReadsReturn() external record(r + 1) returns (uint256 r) {
        r = 9;
    }

    /// Um argumento em memory é passado por referência: o corpo vê a escrita do modificador, e
    /// o modificador vê, depois do `_`, a escrita do corpo.
    function memoryArg(uint256[] memory p) external writeMem(p) returns (uint256) {
        p[1] = 22;
        return p[0] * 100 + p[1];
    }

    /// Um argumento em storage para um parâmetro em memory é copiado.
    function storageCopied() external touchCopy(arr) returns (uint256) {
        return arr[0];
    }

    function pushArr(uint256 v) external {
        arr.push(v);
    }

    /// Um parâmetro ponteiro de storage escreve no storage.
    function storagePointer() external touchStorage(rec) returns (uint256) {
        return rec.x;
    }

    /// Modificadores também rodam em chamadas internas.
    function internalTarget() internal bump returns (uint256) {
        return count;
    }

    function callsInternal() external returns (uint256) {
        uint256 first = internalTarget();
        uint256 second = internalTarget();
        return first * 10 + second;
    }

    /// Com o `_` num desvio não tomado, o corpo não roda e a função devolve os valores padrão.
    function skippedBody(bool c) external onlyIf(c) returns (uint256 r) {
        r = 5;
        s = 8;
    }

    /// Um revert depois do `_` desfaz também as escritas do corpo.
    function revertAfterBody() external failAfter {
        s = 1;
    }

    /// As locais do modificador sobrevivem ao corpo, mesmo com uma local do corpo de mesmo nome.
    function localSurvives() external keepLocal returns (uint256) {
        uint256 z = 1;
        return z;
    }

    /// O mesmo modificador aplicado duas vezes roda duas vezes.
    function twice() external bump bump returns (uint256) {
        return count;
    }
}

contract ModifiersTest is Base {
    ModifierFacts internal m;

    function setUp() public {
        m = new ModifierFacts();
    }

    function test_modifierArgsAtEntry() public {
        expectReturn(address(m), abi.encodeCall(m.argsAtEntry, ()), abi.encode(uint256(5)));
    }

    function test_modifierArgReadsReturn() public {
        expectReturn(address(m), abi.encodeCall(m.argReadsReturn, ()), abi.encode(uint256(9)));
        require(m.seenByModifier() == 1, "return variable is zero at entry");
    }

    function test_modifierMemoryShared() public {
        uint256[] memory p = new uint256[](2);
        expectReturn(address(m), abi.encodeCall(m.memoryArg, (p)), abi.encode(uint256(1122)));
        require(m.seenByModifier() == 22, "modifier sees the body's write");
    }

    function test_modifierStorageArgCopied() public {
        m.pushArr(1);
        expectReturn(address(m), abi.encodeCall(m.storageCopied, ()), abi.encode(uint256(1)));
        require(m.arr(0) == 1, "storage untouched");
    }

    function test_modifierStoragePointer() public {
        expectReturn(address(m), abi.encodeCall(m.storagePointer, ()), abi.encode(uint256(42)));
    }

    function test_modifierInternalCall() public {
        expectReturn(address(m), abi.encodeCall(m.callsInternal, ()), abi.encode(uint256(12)));
    }

    function test_modifierSkippedBody() public {
        expectReturn(address(m), abi.encodeCall(m.skippedBody, (false)), abi.encode(uint256(0)));
        require(m.s() == 0, "body skipped");
        expectReturn(address(m), abi.encodeCall(m.skippedBody, (true)), abi.encode(uint256(5)));
        require(m.s() == 8, "body ran");
    }

    function test_modifierRevertAfterBody() public {
        expectRevert(address(m), abi.encodeCall(m.revertAfterBody, ()), errorData("after"));
        require(m.s() == 0, "body write undone");
    }

    function test_modifierLocalSurvives() public {
        expectReturn(address(m), abi.encodeCall(m.localSurvives, ()), abi.encode(uint256(1)));
        require(m.seenByModifier() == 7, "modifier local kept its value");
    }

    function test_modifierTwice() public {
        expectReturn(address(m), abi.encodeCall(m.twice, ()), abi.encode(uint256(2)));
    }

    /// O modificador do construtor roda depois dos inicializadores.
    function test_ctorModifierAfterInitializers() public view {
        require(m.seenByModifier() == 3, "initializer ran before the constructor modifier");
    }
}
