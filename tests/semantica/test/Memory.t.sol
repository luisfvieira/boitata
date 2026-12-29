// SPDX-License-Identifier: Apache-2.0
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

    /// Cada elemento de tipo referência de um array novo é um objeto próprio.
    function distinctElements() external pure returns (uint256, uint256, uint256) {
        Inner[] memory a = new Inner[](2);
        a[0].w = 1;
        Inner[2] memory b;
        b[0].w = 2;
        uint256[2][] memory c = new uint256[2][](2);
        c[0][0] = 3;
        return (a[1].w, b[1].w, c[1][0]);
    }

    /// O construtor de struct copia um argumento em storage e compartilha um em memory.
    function constructorArguments() external returns (uint256, uint256) {
        stored.inner.w = 4;
        Inner memory i = Inner(6);
        Outer memory o = Outer(1, stored.inner, stored.list);
        Outer memory o2 = Outer(1, i, new uint256[](0));
        stored.inner.w = 40;
        i.w = 60;
        return (o.inner.w, o2.inner.w);
    }

    uint256 internal counter;

    function next() internal returns (uint256) {
        counter += 1;
        return counter;
    }

    /// Os argumentos do construtor de struct são avaliados da esquerda para a direita.
    function constructorOrder() external returns (uint256, uint256) {
        Outer memory o = Outer(next(), Inner(next()), new uint256[](0));
        return (o.v, o.inner.w);
    }

    function fresh() internal pure returns (Inner memory r) {
        r.w += 1;
    }

    function same(Inner memory p) internal pure returns (Inner memory) {
        return p;
    }

    /// Um retorno em memory começa como um objeto novo a cada chamada; devolver um
    /// parâmetro em memory devolve a mesma referência.
    function memoryReturns() external pure returns (uint256, uint256) {
        Inner memory a = fresh();
        Inner memory b = fresh();
        a.w = 5;
        Inner memory p = Inner(1);
        Inner memory q = same(p);
        q.w = 3;
        return (b.w, p.w);
    }

    /// Gravar num campo ou elemento em memory: compartilha uma origem em memory e copia
    /// uma em storage.
    function fieldWrites() external returns (uint256, uint256) {
        Inner memory p = Inner(1);
        Inner[] memory arr = new Inner[](1);
        arr[0] = p;
        p.w = 9;
        Outer memory o;
        stored.inner.w = 3;
        o.inner = stored.inner;
        stored.inner.w = 30;
        return (arr[0].w, o.inner.w);
    }

    function bumpMemory(Inner memory p) internal pure {
        p.w += 1;
    }

    /// Um argumento em storage para um parâmetro em memory é copiado.
    function storageToMemoryParam() external returns (uint256) {
        stored.inner.w = 7;
        bumpMemory(stored.inner);
        return stored.inner.w;
    }

    /// Cópia de memory para storage: o array dinâmico do destino encolhe para o comprimento
    /// da origem.
    function copyShrinks() external returns (uint256, uint256) {
        delete stored;
        stored.list.push(1);
        stored.list.push(2);
        stored.list.push(3);
        Outer memory m = Outer(5, Inner(6), new uint256[](1));
        m.list[0] = 8;
        stored = m;
        return (stored.list.length, stored.list[0]);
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

    function test_distinctElements() public {
        expectReturn(a(), abi.encodeCall(t.distinctElements, ()), abi.encode(uint256(0), uint256(0), uint256(0)));
    }

    function test_constructorArguments() public {
        expectReturn(a(), abi.encodeCall(t.constructorArguments, ()), abi.encode(uint256(4), uint256(60)));
        expectReturn(a(), abi.encodeCall(t.constructorOrder, ()), abi.encode(uint256(1), uint256(2)));
    }

    function test_memoryReturns() public {
        expectReturn(a(), abi.encodeCall(t.memoryReturns, ()), abi.encode(uint256(1), uint256(3)));
    }

    function test_fieldWrites() public {
        expectReturn(a(), abi.encodeCall(t.fieldWrites, ()), abi.encode(uint256(9), uint256(3)));
        expectReturn(a(), abi.encodeCall(t.storageToMemoryParam, ()), abi.encode(uint256(7)));
    }

    function test_copyShrinks() public {
        expectReturn(a(), abi.encodeCall(t.copyShrinks, ()), abi.encode(uint256(1), uint256(8)));
    }
}
