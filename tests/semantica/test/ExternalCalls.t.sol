// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";

/// Fatos de execução das chamadas externas de alto nível (F3b, incremento 8a, ADR 0018). Os
/// demais (bubbling, valor, getters, código ausente, try/catch, baixo nível) estão em
/// `Calls.t.sol`.

/// Retornos de tipos diferentes dos que o chamador espera (a ABI abstrata: dec(τ_d, enc(τ_o, d))).
contract Wide {
    function neg() external pure returns (int8) {
        return -1;
    }

    function yes() external pure returns (bool) {
        return true;
    }

    function b1() external pure returns (bytes1) {
        return 0xab;
    }

    function two() external pure returns (uint256) {
        return 2;
    }
}

interface IWide {
    function neg() external returns (uint256);
    function yes() external returns (uint256);
    function b1() external returns (uint256);
    function two() external returns (bool);
}

interface IWideSigned {
    function neg() external returns (int16);
    function b1() external returns (bytes2);
}

interface IWideNarrow {
    function b1() external returns (uint8);
}

/// Escritas em modo estático: chamadas por uma interface que declara as funções `view`.
contract StaticTarget {
    uint256[] internal full;
    uint256[] internal empty;
    uint256 internal x;

    constructor() {
        full.push(1);
    }

    function doPush() external returns (uint256) {
        full.push(2);
        return 1;
    }

    function doPop() external returns (uint256) {
        full.pop();
        return 1;
    }

    function popEmpty() external returns (uint256) {
        empty.pop();
        return 1;
    }

    function doDelete() external returns (uint256) {
        delete x;
        return 1;
    }

    /// Uma chamada que não é estática feita de dentro de um quadro estático.
    function nested(IWriter w) external returns (uint256) {
        return w.write();
    }

    /// Valor enviado de dentro de um quadro estático.
    function nestedPay(IPayee p) external returns (uint256) {
        return p.take{value: 1}();
    }

    receive() external payable {}
}

interface IStaticTarget {
    function doPush() external view returns (uint256);
    function doPop() external view returns (uint256);
    function popEmpty() external view returns (uint256);
    function doDelete() external view returns (uint256);
    function nested(IWriter w) external view returns (uint256);
    function nestedPay(IPayee p) external view returns (uint256);
}

interface IWriter {
    function write() external returns (uint256);
}

contract Writer is IWriter {
    uint256 public n;

    function write() external returns (uint256) {
        n += 1;
        return n;
    }
}

interface IPayee {
    function take() external payable returns (uint256);
}

contract Payee is IPayee {
    function take() external payable returns (uint256) {
        return msg.value;
    }
}

/// Reentrância: o chamado vê as escritas que o chamador fez antes da chamada, e o chamador vê
/// as escritas que o chamado fez nele.
contract Reentered {
    uint256 public n;

    function outer(IPeeker p) external returns (uint256) {
        n = 1;
        uint256 seen = p.peek(this);
        return seen * 100 + n;
    }

    function bump() external {
        n += 10;
    }
}

interface IPeeker {
    function peek(Reentered r) external returns (uint256);
}

contract Peeker is IPeeker {
    function peek(Reentered r) external returns (uint256) {
        r.bump();
        return r.n();
    }
}

/// Um argumento em memória é copiado: o chamado não altera o objeto do chamador.
contract Mutator {
    function mutate(uint256[] memory xs) external pure returns (uint256) {
        xs[0] = 9;
        return xs[0];
    }
}

/// O despacho compara assinaturas canônicas: `uint8` não é `uint256`, mas um contrato é
/// `address`.
contract Sig {
    function g(uint256 v) external pure returns (uint256) {
        return v;
    }

    function h(address a) external pure returns (address) {
        return a;
    }
}

interface ISig {
    function g(uint8 v) external returns (uint256);
    function h(ISig a) external returns (address);
}

contract ExtCaller {
    function crossNeg(IWide w) external returns (uint256) {
        return w.neg();
    }

    function crossYes(IWide w) external returns (uint256) {
        return w.yes();
    }

    function crossBytes(IWide w) external returns (uint256) {
        return w.b1();
    }

    function crossBool(IWide w) external returns (bool) {
        return w.two();
    }

    function crossSigned(IWideSigned w) external returns (int16) {
        return w.neg();
    }

    function crossBytes2(IWideSigned w) external returns (bytes2) {
        return w.b1();
    }

    function crossNarrow(IWideNarrow w) external returns (uint8) {
        return w.b1();
    }

    function sPush(IStaticTarget t) external view returns (uint256) {
        return t.doPush();
    }

    function sPop(IStaticTarget t) external view returns (uint256) {
        return t.doPop();
    }

    function sPopEmpty(IStaticTarget t) external view returns (uint256) {
        return t.popEmpty();
    }

    function sDelete(IStaticTarget t) external view returns (uint256) {
        return t.doDelete();
    }

    function sNested(IStaticTarget t, IWriter w) external view returns (uint256) {
        return t.nested(w);
    }

    function sNestedPay(IStaticTarget t, IPayee p) external view returns (uint256) {
        return t.nestedPay(p);
    }

    function copy(Mutator m) external pure returns (uint256) {
        uint256[] memory a = new uint256[](1);
        uint256 r = m.mutate(a);
        return a[0] * 10 + r;
    }

    function sigNarrow(ISig s) external returns (uint256) {
        return s.g(7);
    }

    function sigContract(ISig s) external returns (address) {
        return s.h(s);
    }
}

contract ExternalCallsTest is Base {
    ExtCaller internal caller;

    function setUp() public {
        caller = new ExtCaller();
    }

    function c() internal view returns (address) {
        return address(caller);
    }

    /// Uma escrita em modo estático é uma parada excepcional, que consome todo o gás repassado:
    /// as chamadas que falham assim recebem um limite de gás.
    function expectRevertCapped(bytes memory callData, bytes memory expected) internal {
        (bool ok, bytes memory ret) = c().call{gas: 2_000_000}(callData);
        require(!ok, "expected revert");
        require(same(ret, expected), "unexpected revert data");
    }

    // Um retorno é a palavra do chamado decodificada com o tipo do chamador: int8 -1 vira
    // 2^256 - 1 em uint256 e -1 em int16; bool vira 0/1; bytes1 fica alinhado à esquerda;
    // uma palavra que não representa um valor do tipo esperado reverte sem dados.
    function test_crossTypeDecoding() public {
        address w = address(new Wide());
        expectReturn(c(), abi.encodeCall(caller.crossNeg, (IWide(w))), abi.encode(type(uint256).max));
        expectReturn(c(), abi.encodeCall(caller.crossYes, (IWide(w))), abi.encode(uint256(1)));
        expectReturn(c(), abi.encodeCall(caller.crossBytes, (IWide(w))), abi.encode(uint256(0xab) << 248));
        expectRevert(c(), abi.encodeCall(caller.crossBool, (IWide(w))), "");
        expectReturn(c(), abi.encodeCall(caller.crossSigned, (IWideSigned(w))), abi.encode(int16(-1)));
        expectReturn(c(), abi.encodeCall(caller.crossBytes2, (IWideSigned(w))), abi.encode(bytes2(0xab00)));
        expectRevert(c(), abi.encodeCall(caller.crossNarrow, (IWideNarrow(w))), "");
    }

    // Em modo estático, push, pop e delete em storage revertem sem dados; o pop de um array
    // vazio dá Panic(0x31) antes da escrita.
    function test_staticWrites() public {
        IStaticTarget t = IStaticTarget(address(new StaticTarget()));
        expectRevertCapped(abi.encodeCall(caller.sPush, (t)), "");
        expectRevertCapped(abi.encodeCall(caller.sPop, (t)), "");
        expectRevertCapped(abi.encodeCall(caller.sDelete, (t)), "");
        expectRevertCapped(abi.encodeCall(caller.sPopEmpty, (t)), panicData(0x31));
    }

    // O modo estático é herdado: uma chamada comum feita pelo chamado estático também não
    // escreve, e enviar valor reverte no quadro estático.
    function test_staticInherited() public {
        StaticTarget st = new StaticTarget();
        vm.deal(address(st), 1 ether);
        Writer w = new Writer();
        IStaticTarget t = IStaticTarget(address(st));
        expectRevertCapped(abi.encodeCall(caller.sNested, (t, w)), "");
        require(st.nested(w) == 1, "the same call outside static mode writes");
        expectRevertCapped(abi.encodeCall(caller.sNestedPay, (t, new Payee())), "");
        require(st.nestedPay(new Payee()) == 1, "value sent outside static mode");
    }

    // Reentrância: o chamado lê o storage do chamador já escrito (n = 1), escreve nele por
    // outra chamada (n += 10), e o chamador vê o valor novo depois da chamada.
    function test_reentrancyState() public {
        Reentered r = new Reentered();
        Peeker p = new Peeker();
        require(r.outer(p) == 1111, "callee saw n == 11 and caller sees n == 11");
    }

    // Argumentos em memória são copiados para a chamada externa.
    function test_externalMemoryCopy() public {
        Mutator m = new Mutator();
        expectReturn(c(), abi.encodeCall(caller.copy, (m)), abi.encode(uint256(9)));
    }

    // Assinaturas: g(uint8) não casa com g(uint256) (sem fallback, reverte sem dados), e um
    // parâmetro de tipo contrato tem a assinatura de address.
    function test_signatureMismatch() public {
        ISig s = ISig(address(new Sig()));
        expectRevert(c(), abi.encodeCall(caller.sigNarrow, (s)), "");
        expectReturn(c(), abi.encodeCall(caller.sigContract, (s)), abi.encode(address(s)));
    }
}
