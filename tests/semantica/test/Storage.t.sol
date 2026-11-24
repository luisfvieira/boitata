// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";

contract StorageTarget {
    struct P {
        uint256 v;
    }

    struct WithMap {
        uint256 x;
        mapping(uint256 => uint256) m;
    }

    uint256[] public arr;
    uint16[3] public slots;
    P[] internal ps;
    WithMap[] internal ws;
    WithMap internal single;
    uint256[3] internal fixedArr;

    /// Ponteiro para um elemento removido por pop: escrita e leitura pelo ponteiro, depois push().
    function danglingAfterPop() external returns (uint256 viaPointer, uint256 afterPush) {
        ps.push(P(7));
        P storage p = ps[0];
        ps.pop();
        p.v = 42;
        viaPointer = p.v;
        ps.push();
        afterPush = ps[0].v;
    }

    /// pop zera o elemento removido (lido depois por um ponteiro pendente).
    function popClears() external returns (uint256 viaPointer) {
        ps.push(P(7));
        P storage p = ps[0];
        ps.pop();
        viaPointer = p.v;
    }

    /// Atribuição storage -> storage que encolhe o array zera os elementos excedentes.
    P[] internal shorter;

    function danglingAfterShrink() external returns (uint256 viaPointer) {
        ps.push(P(1));
        ps.push(P(2));
        ps.push(P(3));
        shorter.push(P(9));
        shorter.push(P(8));
        P storage p = ps[2];
        ps = shorter;
        viaPointer = p.v;
    }

    /// delete numa struct com mapeamento zera os outros campos e preserva o mapeamento.
    function deleteKeepsMapping() external returns (uint256 x, uint256 m) {
        single.x = 5;
        single.m[1] = 9;
        delete single;
        return (single.x, single.m[1]);
    }

    /// pop seguido de push num array de structs com mapeamento: o mapeamento reaparece.
    function popPushKeepsMapping() external returns (uint256 x, uint256 m) {
        ws.push();
        ws[0].x = 5;
        ws[0].m[1] = 9;
        ws.pop();
        ws.push();
        return (ws[0].x, ws[0].m[1]);
    }

    /// delete no array inteiro e push: o mapeamento do elemento também reaparece.
    function deleteArrayKeepsMapping() external returns (uint256 len, uint256 x, uint256 m) {
        ws.push();
        ws[0].x = 5;
        ws[0].m[1] = 9;
        delete ws;
        len = ws.length;
        ws.push();
        return (len, ws[0].x, ws[0].m[1]);
    }

    function deleteElement() external returns (uint256 len, uint256 first, uint256 second) {
        arr.push(5);
        arr.push(6);
        delete arr[0];
        return (arr.length, arr[0], arr[1]);
    }

    function deleteFixed() external returns (uint256 len, uint256 v) {
        fixedArr[1] = 4;
        delete fixedArr;
        return (fixedArr.length, fixedArr[1]);
    }

    function outOfBounds() external view returns (uint256) {
        return arr[10];
    }

    function fixedOutOfBounds(uint256 i) external view returns (uint256) {
        return fixedArr[i];
    }

    function popEmpty() external {
        arr.pop();
    }

    /// Cópia storage -> storage é profunda: alterar a origem depois não afeta o destino.
    P internal src;
    P internal dst;

    function storageCopy() external returns (uint256) {
        src.v = 1;
        dst = src;
        src.v = 2;
        return dst.v;
    }

    /// Ponteiro local reapontado não copia nada.
    function pointerRebind() external returns (uint256, uint256) {
        src.v = 1;
        dst.v = 2;
        P storage q = src;
        q = dst;
        q.v = 3;
        return (src.v, dst.v);
    }

    /// Mapeamento: chave ausente lê o valor padrão; mapeamento aninhado.
    mapping(address => mapping(uint256 => bool)) internal flags;

    function mappingDefault(address who) external returns (bool before, bool afterSet) {
        before = flags[who][1];
        flags[who][1] = true;
        afterSet = flags[who][1];
    }
}

contract StorageTest is Base {
    StorageTarget internal t;

    function setUp() public {
        t = new StorageTarget();
    }

    function a() internal view returns (address) {
        return address(t);
    }

    // push() não zera a posição: um valor escrito por ponteiro pendente depois de pop reaparece.
    function test_danglingAfterPop() public {
        expectReturn(a(), abi.encodeCall(t.danglingAfterPop, ()), abi.encode(uint256(42), uint256(42)));
    }

    function test_popClears() public {
        expectReturn(a(), abi.encodeCall(t.popClears, ()), abi.encode(uint256(0)));
    }

    function test_danglingAfterShrink() public {
        expectReturn(a(), abi.encodeCall(t.danglingAfterShrink, ()), abi.encode(uint256(0)));
    }

    function test_deleteKeepsMapping() public {
        expectReturn(a(), abi.encodeCall(t.deleteKeepsMapping, ()), abi.encode(uint256(0), uint256(9)));
    }

    function test_popPushKeepsMapping() public {
        expectReturn(a(), abi.encodeCall(t.popPushKeepsMapping, ()), abi.encode(uint256(0), uint256(9)));
    }

    function test_deleteArrayKeepsMapping() public {
        expectReturn(a(), abi.encodeCall(t.deleteArrayKeepsMapping, ()), abi.encode(uint256(0), uint256(0), uint256(9)));
    }

    function test_deleteElement() public {
        expectReturn(a(), abi.encodeCall(t.deleteElement, ()), abi.encode(uint256(2), uint256(0), uint256(6)));
    }

    function test_deleteFixed() public {
        expectReturn(a(), abi.encodeCall(t.deleteFixed, ()), abi.encode(uint256(3), uint256(0)));
    }

    // O getter de um array público fora do comprimento reverte sem dados, e não com
    // Panic(0x32) como o acesso a[i] (os dois geradores).
    function test_getterOutOfRange() public {
        expectRevert(a(), abi.encodeWithSignature("arr(uint256)", 0), "");
        expectRevert(a(), abi.encodeWithSignature("slots(uint256)", 3), "");
        expectReturn(a(), abi.encodeWithSignature("slots(uint256)", 2), abi.encode(uint16(0)));
    }

    function test_panics() public {
        expectPanic(a(), abi.encodeCall(t.outOfBounds, ()), 0x32);
        expectPanic(a(), abi.encodeCall(t.fixedOutOfBounds, (3)), 0x32);
        expectPanic(a(), abi.encodeCall(t.popEmpty, ()), 0x31);
    }

    function test_storageCopyIsDeep() public {
        expectReturn(a(), abi.encodeCall(t.storageCopy, ()), abi.encode(uint256(1)));
    }

    function test_pointerRebind() public {
        expectReturn(a(), abi.encodeCall(t.pointerRebind, ()), abi.encode(uint256(1), uint256(3)));
    }

    function test_mappingDefault() public {
        expectReturn(a(), abi.encodeCall(t.mappingDefault, (address(this))), abi.encode(false, true));
    }
}
