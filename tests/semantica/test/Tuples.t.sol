// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";

/// Tuplas (F13b, ADR 0032), no MiniSol. Os mesmos fatos são conferidos no interpretador pelo
/// grupo "tuplas: fatos de execução" de hs/solpbt-core/test.
contract TupleTarget {
    uint256 public g1 = 1;
    uint256 public g2 = 2;
    uint256 public bumps;

    function two() internal pure returns (uint8, uint8) {
        return (200, 100);
    }

    function bump() external returns (uint256) {
        bumps += 1;
        return bumps;
    }

    /// Os componentes são avaliados antes de qualquer gravação: troca de variáveis de estado
    /// e de locais.
    function swapValues(uint256 x, uint256 y) external returns (uint256, uint256) {
        (g1, g2) = (g2, g1);
        (x, y) = (y, x);
        return (x * 10 + y, g1 * 10 + g2);
    }

    /// Os componentes são avaliados da esquerda para a direita: com os dois falhando, vale a
    /// falha do primeiro, na atribuição, na declaração e no `return`.
    function orderAssign(uint256 z, uint256 x) external pure returns (uint256 p, uint256 q) {
        (p, q) = (1 / z, x + 1);
    }

    function orderDecl(uint256 z, uint256 x) external pure returns (uint256) {
        (uint256 p, uint256 q) = (1 / z, x + 1);
        return p + q;
    }

    function orderReturn(uint256 z, uint256 x) external pure returns (uint256, uint256) {
        return (1 / z, x + 1);
    }

    /// Os retornos convertem para os tipos declarados na desestruturação.
    function convert() external pure returns (uint256) {
        (uint256 p, uint16 q) = two();
        return p + q;
    }

    /// Um componente omitido é avaliado.
    function omitted() external returns (uint256 a) {
        (a, ) = (1, this.bump());
    }

    /// O `return` de tupla avalia todos os componentes antes de gravar os retornos.
    function namedReturns() external pure returns (uint256 a, uint256 b) {
        a = 1;
        b = 2;
        return (b, a);
    }
}

/// Atribuições com desestruturação de tipos referência em storage, fora do MiniSol
/// (R-TUPLE-REF): as gravações são feitas da direita para a esquerda, e a origem em storage é
/// lida na gravação.
contract TupleStorageTarget {
    struct S {
        uint256 a;
    }

    S s;
    S s2;
    string sa = "a";
    string sb = "b";

    function storageStructs() external returns (uint256, uint256) {
        s.a = 1;
        s2.a = 2;
        (s, s2) = (s2, s);
        return (s.a, s2.a);
    }

    function storageStrings() external returns (string memory, string memory) {
        (sa, sb) = (sb, sa);
        return (sa, sb);
    }
}

contract TuplesTest is Base {
    TupleTarget internal t;
    TupleStorageTarget internal ts;

    function setUp() public {
        t = new TupleTarget();
        ts = new TupleStorageTarget();
    }

    function test_tupleSwapValues() public {
        (uint256 locals, uint256 states) = t.swapValues(3, 4);
        require(locals == 43 && states == 21, "swap");
    }

    function test_tupleComponentsLeftToRight() public {
        uint256 max = type(uint256).max;
        expectPanic(address(t), abi.encodeCall(t.orderAssign, (0, max)), 0x12);
        expectPanic(address(t), abi.encodeCall(t.orderDecl, (0, max)), 0x12);
        expectPanic(address(t), abi.encodeCall(t.orderReturn, (0, max)), 0x12);
    }

    function test_tupleDeclConversion() public view {
        require(t.convert() == 300, "conversion");
    }

    function test_tupleOmittedEvaluated() public {
        require(t.omitted() == 1 && t.bumps() == 1, "omitted");
    }

    function test_tupleReturnBeforeWrite() public view {
        (uint256 a, uint256 b) = t.namedReturns();
        require(a == 2 && b == 1, "return");
    }

    function test_tupleStorageRightToLeft() public {
        (uint256 a, uint256 b) = ts.storageStructs();
        require(a == 1 && b == 1, "structs");
        (string memory x, string memory y) = ts.storageStrings();
        require(keccak256(bytes(x)) == keccak256("a") && keccak256(bytes(y)) == keccak256("a"), "strings");
    }
}
