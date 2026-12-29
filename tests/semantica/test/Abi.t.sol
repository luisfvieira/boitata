// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";

/// Fronteira ABI com valores profundos (F3b, incremento 3c, ADR 0013).
contract AbiTarget {
    enum Kind {
        A,
        B
    }

    struct Pair {
        Kind kind;
        bool flag;
        uint8 small;
    }

    struct Inner {
        uint256 w;
        uint256[] list;
        uint8[2] fixedPair;
    }

    struct Outer {
        uint256 v;
        Inner inner;
        mapping(uint256 => uint256) m;
        uint256[] skipped;
    }

    struct Twin {
        Inner a;
        Inner b;
    }

    Outer public outer;
    Outer[] public outers;

    function sumSmall(uint8[] memory xs) external pure returns (uint256 s) {
        for (uint256 i = 0; i < xs.length; i++) {
            s += xs[i];
        }
    }

    function pairKind(Pair memory p) external pure returns (uint256) {
        return uint256(p.kind);
    }

    function fixedSum(uint8[2] memory xs) external pure returns (uint256) {
        return uint256(xs[0]) + xs[1];
    }

    /// Não lê os elementos: a validação acontece na decodificação.
    function outerLength(uint8[][] memory xss) external pure returns (uint256) {
        return xss.length;
    }

    /// Dois campos que apontam para o mesmo objeto: o retorno codifica o conteúdo duas vezes.
    function sharedReturn() external pure returns (Twin memory t) {
        Inner memory i = Inner(1, new uint256[](1), [uint8(2), 3]);
        t.a = i;
        t.b = i;
        i.w = 7;
        i.list[0] = 8;
    }

    /// Um parâmetro em memória pode ser alterado e devolvido.
    function bumpAll(uint256[] memory xs) external pure returns (uint256[] memory) {
        for (uint256 i = 0; i < xs.length; i++) {
            xs[i] += 1;
        }
        return xs;
    }

    function setOuter(uint256 v, Inner memory i) external {
        outer.v = v;
        outer.inner = i;
        outer.m[1] = 1;
        outer.skipped.push(9);
    }

    function pushOuter(uint256 v, Inner memory i) external {
        Outer storage o = outers.push();
        o.v = v;
        o.inner = i;
    }
}

contract AbiCtor {
    AbiTarget.Inner internal stored;
    uint256 internal total;

    constructor(AbiTarget.Inner memory i, uint8[] memory xs) {
        stored = i;
        for (uint256 k = 0; k < xs.length; k++) {
            total += xs[k];
        }
    }

    function get() external view returns (AbiTarget.Inner memory, uint256) {
        return (stored, total);
    }
}

contract AbiTest is Base {
    AbiTarget internal target;

    struct WidePair {
        uint256 kind;
        uint256 flag;
        uint256 small;
    }

    function setUp() public {
        target = new AbiTarget();
    }

    function t() internal view returns (address) {
        return address(target);
    }

    function inner(uint256 w, uint256 x, uint8 a, uint8 b) internal pure returns (AbiTarget.Inner memory i) {
        i.w = w;
        i.list = new uint256[](1);
        i.list[0] = x;
        i.fixedPair = [a, b];
    }

    // Cada componente de um argumento profundo é validado pelo tipo do parâmetro, mesmo os que a
    // função não lê; um componente inválido faz a chamada reverter sem dados.
    function test_deepArgumentDecoding() public {
        uint256[] memory ok = new uint256[](2);
        ok[0] = 1;
        ok[1] = 2;
        expectReturn(t(), abi.encodeWithSelector(AbiTarget.sumSmall.selector, ok), abi.encode(uint256(3)));
        uint256[] memory bad = new uint256[](2);
        bad[0] = 1;
        bad[1] = 300;
        expectRevert(t(), abi.encodeWithSelector(AbiTarget.sumSmall.selector, bad), "");

        bytes4 pk = AbiTarget.pairKind.selector;
        expectReturn(t(), abi.encodeWithSelector(pk, WidePair(1, 1, 255)), abi.encode(uint256(1)));
        expectRevert(t(), abi.encodeWithSelector(pk, WidePair(2, 0, 0)), "");
        expectRevert(t(), abi.encodeWithSelector(pk, WidePair(0, 2, 0)), "");
        expectRevert(t(), abi.encodeWithSelector(pk, WidePair(0, 0, 256)), "");

        uint256[2] memory fixedBad = [uint256(1), 256];
        expectRevert(t(), abi.encodeWithSelector(AbiTarget.fixedSum.selector, fixedBad), "");

        uint256[][] memory nested = new uint256[][](2);
        nested[0] = new uint256[](1);
        nested[1] = new uint256[](1);
        nested[1][0] = 300;
        expectRevert(t(), abi.encodeWithSelector(AbiTarget.outerLength.selector, nested), "");
        nested[1][0] = 255;
        expectReturn(t(), abi.encodeWithSelector(AbiTarget.outerLength.selector, nested), abi.encode(uint256(2)));
    }

    // O retorno é o valor profundo: um objeto compartilhado aparece por inteiro em cada posição,
    // com o conteúdo do fim da execução.
    function test_deepReturns() public {
        AbiTarget.Twin memory tw;
        tw.a = inner(7, 8, 2, 3);
        tw.b = inner(7, 8, 2, 3);
        expectReturn(t(), abi.encodeCall(AbiTarget.sharedReturn, ()), abi.encode(tw));
        uint256[] memory xs = new uint256[](2);
        xs[0] = 1;
        xs[1] = 5;
        uint256[] memory ys = new uint256[](2);
        ys[0] = 2;
        ys[1] = 6;
        expectReturn(t(), abi.encodeCall(AbiTarget.bumpAll, (xs)), abi.encode(ys));
    }

    // O getter de uma struct omite os arrays e mapeamentos do primeiro nível, mas devolve um
    // campo struct por inteiro, inclusive os arrays dele; o mesmo vale para elementos de array.
    function test_structGetter() public {
        target.setOuter(1, inner(2, 3, 4, 5));
        expectReturn(t(), abi.encodeWithSignature("outer()"), abi.encode(uint256(1), inner(2, 3, 4, 5)));
        target.pushOuter(6, inner(7, 8, 9, 10));
        expectReturn(
            t(), abi.encodeWithSignature("outers(uint256)", 0), abi.encode(uint256(6), inner(7, 8, 9, 10))
        );
        expectRevert(t(), abi.encodeWithSignature("outers(uint256)", 1), "");
    }

    // O construtor recebe valores profundos como uma função pública.
    function test_ctorDeepArgs() public {
        uint8[] memory xs = new uint8[](3);
        xs[0] = 1;
        xs[1] = 2;
        xs[2] = 3;
        AbiCtor k = new AbiCtor(inner(4, 5, 6, 7), xs);
        expectReturn(address(k), abi.encodeCall(AbiCtor.get, ()), abi.encode(inner(4, 5, 6, 7), uint256(6)));
    }
}
