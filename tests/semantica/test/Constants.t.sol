// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";

/// Variáveis constant e immutable (F3b, incremento 5, ADR 0015).
contract ConstTarget {
    uint8 constant A = 255;
    uint8 constant B = A + 1;
    uint8 public constant OVER = A + 1;
    uint8 constant LATER = EARLY + 1;
    uint8 constant EARLY = 2;
    uint8 constant W = 0;
    uint256 constant D = 1 / uint256(W);
    uint8 constant H = 200;
    uint16 constant WIDE = H + H;
    uint8 public constant PUB = 42;

    function overflowAtUse() external pure returns (uint8) {
        return B;
    }

    function overflowInUnchecked() external pure returns (uint8) {
        unchecked {
            return B;
        }
    }

    function divisionAtUse() external pure returns (uint256) {
        return D;
    }

    function narrowOperands() external pure returns (uint16) {
        return WIDE;
    }

    function declaredLater() external pure returns (uint8) {
        return LATER;
    }

    function unused() external pure returns (uint8) {
        return EARLY;
    }
}

contract ImmutTarget {
    uint256 public x = 5;
    uint256 public immutable fromInit = x + 1;
    uint256 public seesLater = later;
    uint256 public immutable later = 9;
    uint256 public immutable assigned;
    uint256 public immutable looped;
    uint256 public seenByCallBefore;
    uint256 public seenByCallAfter;

    function readAssigned() internal view returns (uint256) {
        return assigned;
    }

    constructor(uint256 n) {
        seenByCallBefore = readAssigned();
        assigned = n;
        assigned += 1;
        seenByCallAfter = readAssigned();
        for (uint256 i = 0; i < 3; i++) {
            looped = i;
        }
    }
}

contract ConstantsTest is Base {
    ConstTarget internal c;

    function setUp() public {
        c = new ConstTarget();
    }

    /// Uma constante cujo valor transborda não impede a implantação; ler a constante reverte.
    function test_constantOverflowAtUse() public {
        expectPanic(address(c), abi.encodeCall(ConstTarget.overflowAtUse, ()), 0x11);
        expectReturn(address(c), abi.encodeCall(ConstTarget.unused, ()), abi.encode(uint8(2)));
    }

    /// A expressão da constante é avaliada no contexto do uso: num bloco unchecked, trunca.
    function test_constantInUnchecked() public {
        expectReturn(address(c), abi.encodeCall(ConstTarget.overflowInUnchecked, ()), abi.encode(uint8(0)));
    }

    /// Conversões explícitas não são avaliadas na compilação: a divisão por zero reverte no uso.
    function test_constantDivisionAtUse() public {
        expectPanic(address(c), abi.encodeCall(ConstTarget.divisionAtUse, ()), 0x12);
    }

    /// As operações têm os tipos da expressão: H + H transborda uint8 antes da conversão para uint16.
    function test_constantNarrowOperands() public {
        expectPanic(address(c), abi.encodeCall(ConstTarget.narrowOperands, ()), 0x11);
    }

    function test_constantDeclaredLater() public {
        expectReturn(address(c), abi.encodeCall(ConstTarget.declaredLater, ()), abi.encode(uint8(3)));
    }

    /// Uma constante pública tem getter, que avalia a expressão (fora de unchecked).
    function test_constantGetter() public {
        expectReturn(address(c), abi.encodeWithSignature("PUB()"), abi.encode(uint8(42)));
        expectPanic(address(c), abi.encodeWithSignature("OVER()"), 0x11);
    }

    /// Inicializadores de imutáveis rodam na ordem de declaração, com os demais; uma imutável lida
    /// antes do seu inicializador vale o padrão.
    function test_immutableInitializers() public {
        ImmutTarget t = new ImmutTarget(7);
        require(t.fromInit() == 6, "initializer sees x = 5");
        require(t.seesLater() == 0, "later immutable not initialized yet");
        require(t.later() == 9, "later initialized");
    }

    /// No construtor, uma imutável pode ser atribuída várias vezes (inclusive em laço), e funções
    /// chamadas por ele leem o valor corrente.
    function test_immutableAssignments() public {
        ImmutTarget t = new ImmutTarget(7);
        require(t.assigned() == 8, "assigned twice");
        require(t.looped() == 2, "last loop assignment");
        require(t.seenByCallBefore() == 0, "default before assignment");
        require(t.seenByCallAfter() == 8, "called function sees current value");
    }
}
