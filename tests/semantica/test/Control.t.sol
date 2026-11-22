// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";

contract ModifierTarget {
    uint256 public trace;

    modifier after_(uint256 tag) {
        _;
        trace = trace * 10 + tag;
    }

    modifier skip() {
        if (true) return;
        _;
    }

    modifier before_(uint256 tag) {
        trace = trace * 10 + tag;
        _;
    }

    /// return no corpo sai só do corpo: o código depois de _ no modificador ainda roda.
    function earlyReturn() external after_(1) returns (uint256) {
        return 5;
    }

    /// return no modificador pula o corpo; a função devolve os retornos com o valor atual (0).
    function skipped() external after_(1) skip returns (uint256 r) {
        r = 7;
        trace = 99;
    }

    /// Modificadores rodam em ordem; os argumentos são avaliados na entrada de cada um.
    function ordered(uint256 x) external before_(x) before_(x + 1) after_(3) returns (uint256) {
        trace = trace * 10 + 9;
        return trace;
    }

    function reset() external {
        trace = 0;
    }
}

contract ControlTarget {
    error Bad(uint256 code, string why);

    uint256 public counter;

    function bump() internal returns (uint256) {
        counter += 1;
        return counter;
    }

    /// Os argumentos de require são avaliados mesmo com a condição verdadeira.
    function requireEvaluatesArguments() external returns (uint256) {
        require(true, Bad(bump(), "never"));
        return counter;
    }

    function requireEmpty() external pure {
        require(false);
    }

    function requireMessage() external pure {
        require(false, "msg");
    }

    function requireCustom() external pure {
        require(false, Bad(3, "x"));
    }

    function revertEmpty() external pure {
        revert();
    }

    function revertCustom() external pure {
        revert Bad(4, "y");
    }

    function assertFalse() external pure {
        assert(false);
    }

    /// Um revert interno desfaz as escritas do quadro inteiro, inclusive as anteriores.
    function writeThenRevert() external {
        counter = 100;
        revert("undo");
    }

    /// Laço com break/continue e do-while executa o corpo ao menos uma vez.
    function loops() external pure returns (uint256 s, uint256 d) {
        for (uint256 i = 0; i < 10; i++) {
            if (i == 2) continue;
            if (i == 5) break;
            s += i;
        }
        do {
            d += 1;
        } while (false);
    }
}

contract InitOrder {
    uint256 public a = 1;
    uint256 public b = a + 1;
    uint256 public early = readLate();
    uint256 public late = 5;
    uint256 public immutable fixedValue;
    uint256 public seenBefore;
    uint256 public seenAfter;

    function readLate() internal view returns (uint256) {
        return late;
    }

    /// Inicializadores na ordem de declaração, depois o corpo do construtor.
    constructor() {
        a = 10;
        seenBefore = fixedValue;
        fixedValue = 7;
        seenAfter = fixedValue;
    }
}

contract ControlTest is Base {
    ModifierTarget internal m;
    ControlTarget internal c;

    function setUp() public {
        m = new ModifierTarget();
        c = new ControlTarget();
    }

    function test_modifierReturn() public {
        expectReturn(address(m), abi.encodeCall(m.earlyReturn, ()), abi.encode(uint256(5)));
        require(m.trace() == 1, "after_ must run after the body returns");
        m.reset();
        expectReturn(address(m), abi.encodeCall(m.skipped, ()), abi.encode(uint256(0)));
        require(m.trace() == 1, "body skipped, outer modifier continues");
        m.reset();
        expectReturn(address(m), abi.encodeCall(m.ordered, (4)), abi.encode(uint256(459)));
        require(m.trace() == 4593, "modifier order");
    }

    function test_requireEvaluatesArguments() public {
        expectReturn(address(c), abi.encodeCall(c.requireEvaluatesArguments, ()), abi.encode(uint256(1)));
    }

    function test_revertData() public {
        expectRevert(address(c), abi.encodeCall(c.requireEmpty, ()), "");
        expectRevert(address(c), abi.encodeCall(c.requireMessage, ()), errorData("msg"));
        expectRevert(address(c), abi.encodeCall(c.requireCustom, ()), abi.encodeWithSelector(ControlTarget.Bad.selector, 3, "x"));
        expectRevert(address(c), abi.encodeCall(c.revertEmpty, ()), "");
        expectRevert(address(c), abi.encodeCall(c.revertCustom, ()), abi.encodeWithSelector(ControlTarget.Bad.selector, 4, "y"));
        expectPanic(address(c), abi.encodeCall(c.assertFalse, ()), 0x01);
    }

    function test_revertUndoesFrame() public {
        expectRevert(address(c), abi.encodeCall(c.writeThenRevert, ()), errorData("undo"));
        require(c.counter() == 0, "writes before the revert must be undone");
    }

    function test_loops() public {
        expectReturn(address(c), abi.encodeCall(c.loops, ()), abi.encode(uint256(8), uint256(1)));
    }

    function test_initializationOrder() public {
        InitOrder o = new InitOrder();
        require(o.a() == 10, "constructor body runs after initializers");
        require(o.b() == 2, "initializer sees a = 1");
        require(o.early() == 0, "later state variable not initialized yet");
        require(o.late() == 5, "late initialized");
        require(o.seenBefore() == 0, "immutable reads 0 before assignment");
        require(o.seenAfter() == 7 && o.fixedValue() == 7, "immutable after assignment");
    }
}
