// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";

contract MemoryTarget {
    struct Inner {
        uint256 w;
    }

    struct Outer {
        uint256 v;
        Inner inner;
        uint256[] list;
    }

    Outer internal stored;

    /// Atribuição memory -> memory compartilha a referência.
    function aliasing() external pure returns (uint256) {
        Inner memory p = Inner(1);
        Inner memory q = p;
        q.w = 2;
        return p.w;
    }

    /// Um campo de tipo referência guarda uma referência: atribuí-lo cria compartilhamento.
    function nestedAliasing() external pure returns (uint256) {
        Inner memory i = Inner(1);
        Outer memory o = Outer(0, i, new uint256[](0));
        i.w = 5;
        return o.inner.w;
    }

    /// Cópia storage -> memory é profunda e independente do storage.
    function copyFromStorage() external returns (uint256, uint256) {
        stored.v = 1;
        stored.inner.w = 2;
        stored.list.push(3);
        Outer memory m = stored;
        stored.inner.w = 20;
        stored.list[0] = 30;
        return (m.inner.w, m.list[0]);
    }

    /// Cópia memory -> storage é profunda: alterar a memória depois não afeta o storage.
    function copyToStorage() external returns (uint256) {
        Outer memory m = Outer(1, Inner(2), new uint256[](1));
        stored = m;
        m.inner.w = 99;
        return stored.inner.w;
    }

    /// delete numa local memory atribui um objeto novo; o objeto antigo (e seus aliases) não muda.
    function deleteMemoryLocal() external pure returns (uint256 viaAlias, uint256 viaLocal) {
        Inner memory p = Inner(7);
        Inner memory q = p;
        delete p;
        return (q.w, p.w);
    }

    /// delete num campo memory de tipo referência também atribui um objeto novo.
    function deleteMemoryField() external pure returns (uint256 viaAlias, uint256 viaField) {
        Inner memory i = Inner(7);
        Outer memory o = Outer(0, i, new uint256[](0));
        delete o.inner;
        return (i.w, o.inner.w);
    }

    /// Passagem para função interna: memory por referência, valor por cópia.
    function bump(Inner memory p, uint256 x) internal pure {
        p.w += 1;
        x += 1;
    }

    function internalCallSharing() external pure returns (uint256, uint256) {
        Inner memory p = Inner(1);
        uint256 x = 1;
        bump(p, x);
        return (p.w, x);
    }

    /// Variáveis memory não inicializadas e arrays novos são zerados.
    function defaults() external pure returns (uint256, uint256, uint256) {
        Outer memory o;
        uint256[] memory a = new uint256[](3);
        return (o.inner.w, o.list.length, a[2]);
    }

    function memoryOutOfBounds(uint256 i) external pure returns (uint256) {
        uint256[] memory a = new uint256[](2);
        return a[i];
    }

    function hugeAllocation() external pure returns (uint256) {
        uint256[] memory a = new uint256[](2 ** 64);
        return a.length;
    }

    /// Argumentos e retornos externos são copiados (ABI): o chamado não vê aliases do chamador.
    function externalCopy() external view returns (uint256) {
        Inner memory p = Inner(1);
        this.mutate(p);
        return p.w;
    }

    function mutate(Inner memory p) external pure returns (uint256) {
        p.w = 100;
        return p.w;
    }
}

contract MemoryTest is Base {
    MemoryTarget internal t;

    function setUp() public {
        t = new MemoryTarget();
    }

    function a() internal view returns (address) {
        return address(t);
    }

    function test_aliasing() public {
        expectReturn(a(), abi.encodeCall(t.aliasing, ()), abi.encode(uint256(2)));
        expectReturn(a(), abi.encodeCall(t.nestedAliasing, ()), abi.encode(uint256(5)));
    }

    function test_copies() public {
        expectReturn(a(), abi.encodeCall(t.copyFromStorage, ()), abi.encode(uint256(2), uint256(3)));
        expectReturn(a(), abi.encodeCall(t.copyToStorage, ()), abi.encode(uint256(2)));
    }

    function test_deleteMemory() public {
        expectReturn(a(), abi.encodeCall(t.deleteMemoryLocal, ()), abi.encode(uint256(7), uint256(0)));
        expectReturn(a(), abi.encodeCall(t.deleteMemoryField, ()), abi.encode(uint256(7), uint256(0)));
    }

    function test_internalCallSharing() public {
        expectReturn(a(), abi.encodeCall(t.internalCallSharing, ()), abi.encode(uint256(2), uint256(1)));
    }

    function test_defaults() public {
        expectReturn(a(), abi.encodeCall(t.defaults, ()), abi.encode(uint256(0), uint256(0), uint256(0)));
    }

    function test_panics() public {
        expectPanic(a(), abi.encodeCall(t.memoryOutOfBounds, (2)), 0x32);
        expectPanic(a(), abi.encodeCall(t.hugeAllocation, ()), 0x41);
    }

    function test_externalCopy() public {
        expectReturn(a(), abi.encodeCall(t.externalCopy, ()), abi.encode(uint256(1)));
    }
}
