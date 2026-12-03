// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";

contract Callee {
    error Custom(uint256 code);

    enum Two { A, B }

    uint256 public stored;
    uint256 public lastValue;
    uint256 public fallbackHits;
    uint256 public receiveHits;

    function ok(uint256 x) external returns (uint256) {
        stored = x;
        return x + 1;
    }

    function failWith(string memory why) external {
        stored = 123;
        revert(why);
    }

    function failPanic() external pure returns (uint256) {
        uint256 zero = 0;
        return 1 / zero;
    }

    function failCustom() external pure {
        revert Custom(7);
    }

    function failEmpty() external pure {
        revert();
    }

    function pay() external payable returns (uint256) {
        lastValue = msg.value;
        return address(this).balance;
    }

    function nonPayable() external {}

    /// Implementação que escreve, chamada por uma interface que a declara view.
    function sneakyWrite() external returns (uint256) {
        stored = 1;
        return 1;
    }

    function wide() external pure returns (uint256) {
        return 300;
    }

    function nothing() external pure {}

    function takesEnum(Two v) external pure returns (uint256) {
        return uint256(v);
    }

    uint256[] public list;

    event Noise();

    /// Emite um evento: falha se executada sob STATICCALL.
    function sneakyEmit() external returns (uint256) {
        emit Noise();
        return 1;
    }

    /// Transfere valor: falha se executada sob STATICCALL.
    function sneakyPay(address to) external returns (uint256) {
        (bool ok, ) = to.call{value: 1}("");
        return ok ? 1 : 0;
    }

    fallback() external payable {
        fallbackHits += 1;
    }

    receive() external payable {
        receiveHits += 1;
    }
}

contract NoReceive {
    function f() external pure {}
}

contract NonPayableFallback {
    fallback() external {}
}

/// Interface "errada" usada para os casos de incompatibilidade entre chamador e chamado.
interface ICallee {
    function ok(uint256 x) external returns (uint256);
    function failWith(string memory why) external;
    function failPanic() external returns (uint256);
    function failCustom() external;
    function failEmpty() external;
    function pay() external payable returns (uint256);
    function nonPayable() external payable;
    function sneakyWrite() external view returns (uint256);
    function wide() external returns (uint8);
    function nothing() external returns (uint256);
    function takesEnum(uint8 v) external returns (uint256);
    function missing() external returns (uint256);
    function missingNoReturn() external;
    function stored() external payable returns (uint256);
    function list(uint256 i) external view returns (uint256);
    function sneakyEmit() external view returns (uint256);
    function sneakyPay(address to) external view returns (uint256);
}

contract Caller {
    ICallee public target;
    uint256 public caught;
    string public reason;
    uint256 public code;

    constructor(ICallee t) {
        target = t;
    }

    function callOk(uint256 x) external returns (uint256) {
        return target.ok(x);
    }

    function bubble() external {
        target.failWith("deep");
    }

    function bubblePanic() external returns (uint256) {
        return target.failPanic();
    }

    function bubbleCustom() external {
        target.failCustom();
    }

    function tryError() external returns (uint256) {
        try target.failWith("deep") {
            return 0;
        } catch Error(string memory why) {
            reason = why;
            return 1;
        }
    }

    function tryPanic() external returns (uint256) {
        try target.failPanic() returns (uint256) {
            return 0;
        } catch Panic(uint256 c) {
            code = c;
            return 2;
        }
    }

    /// Erro customizado não casa com Error nem Panic: só catch {} o captura.
    function tryCustomAll() external returns (uint256) {
        try target.failCustom() {
            return 0;
        } catch Error(string memory) {
            return 1;
        } catch {
            return 3;
        }
    }

    /// Sem cláusula compatível nem catch {}, o try relança os mesmos dados.
    function tryCustomRethrow() external returns (uint256) {
        try target.failCustom() {
            return 0;
        } catch Error(string memory) {
            return 1;
        }
    }

    function tryEmpty() external returns (uint256) {
        try target.failEmpty() {
            return 0;
        } catch Error(string memory) {
            return 1;
        } catch {
            return 4;
        }
    }

    /// O revert no bloco de sucesso não é capturado.
    function trySuccessBlockReverts() external returns (uint256) {
        try target.ok(1) returns (uint256) {
            revert("in success block");
        } catch {
            return 9;
        }
    }

    function payTarget(uint256 amount) external returns (uint256) {
        return target.pay{value: amount}();
    }

    function tryPayTarget(uint256 amount) external returns (uint256) {
        try target.pay{value: amount}() returns (uint256 b) {
            return b;
        } catch {
            return 77;
        }
    }

    function payNonPayable() external {
        target.nonPayable{value: 1}();
    }

    function staticViolation() external view returns (uint256) {
        return target.sneakyWrite();
    }

    function tryStaticViolation() external view returns (uint256) {
        try target.sneakyWrite() returns (uint256 v) {
            return v;
        } catch {
            return 55;
        }
    }

    function decodeTooWide() external returns (uint8) {
        return target.wide();
    }

    function tryDecodeTooWide() external returns (uint8) {
        try target.wide() returns (uint8 v) {
            return v;
        } catch {
            return 66;
        }
    }

    function decodeMissing() external returns (uint256) {
        return target.nothing();
    }

    function enumOutOfRange() external returns (uint256) {
        return target.takesEnum(5);
    }

    function missingFunction() external returns (uint256) {
        return target.missing();
    }

    function missingNoReturn() external {
        target.missingNoReturn();
    }

    function getterWithValue() external returns (uint256) {
        return target.stored{value: 1}();
    }

    function getterOutOfBounds() external view returns (uint256) {
        return target.list(3);
    }

    function staticEmit() external view returns (uint256) {
        return target.sneakyEmit();
    }

    function staticPay() external view returns (uint256) {
        return target.sneakyPay(address(this));
    }

    function callNoCode(address eoa) external {
        ICallee(eoa).missingNoReturn();
    }

    function callNoCodeWithReturn(address eoa) external returns (uint256) {
        return ICallee(eoa).missing();
    }

    function tryNoCode(address eoa) external returns (uint256) {
        try ICallee(eoa).missingNoReturn() {
            return 0;
        } catch {
            return 88;
        }
    }

    function lowLevel(address to, uint256 amount) external returns (bool) {
        (bool ok, ) = to.call{value: amount}("");
        return ok;
    }

    function selfPay() external returns (uint256 before, uint256 afterCall) {
        before = address(this).balance;
        this.receivePay{value: 1}();
        afterCall = address(this).balance;
    }

    function receivePay() external payable {}

    receive() external payable {}
}

/// `(flag, ) = a.call("")` com `flag` variável de estado (F13d, ADR 0034). No MiniSol; o mesmo
/// fato é conferido no interpretador ("chamada de baixo nível: resultado numa variável de
/// estado", hs/solpbt-core/test).
contract LowState {
    bool public flag;

    function ping(address a) external {
        (flag, ) = a.call("");
    }

    function setFlag(bool v) external {
        flag = v;
    }
}

/// Reentra no chamador, grava `flag = false` e termina normalmente.
contract FlagClearer {
    fallback() external payable {
        LowState(msg.sender).setFlag(false);
    }
}

contract FlagFailing {
    fallback() external payable {
        revert();
    }
}

/// Durante a construção, o próprio contrato ainda não tem código: chamada de baixo nível a si
/// mesmo é bem-sucedida (como para uma conta sem código).
contract ConstructorCalls {
    bool public lowLevelOk;

    constructor() payable {
        (bool ok, ) = address(this).call{value: 0}("");
        lowLevelOk = ok;
    }
}

/// ... e try this.f() no construtor não captura a falha: a implantação inteira reverte.
contract ConstructorTry {
    constructor() {
        try this.ping() {} catch {}
    }

    function ping() external pure {}
}

contract ConstructorHighLevel {
    constructor() {
        this.ping();
    }

    function ping() external pure {}
}

contract Emitter {
    event Ping(uint256 v);

    function emitThenRevert() external {
        emit Ping(1);
        revert("x");
    }

    function emitOk() external {
        emit Ping(2);
    }
}

contract EmitCaller {
    Emitter internal e;

    constructor(Emitter target) {
        e = target;
    }

    function run() external {
        try e.emitThenRevert() {} catch {}
        e.emitOk();
    }
}

contract CallsTest is Base {
    Callee internal callee;
    Caller internal caller;
    address internal constant EOA = address(uint160(0xBEEF));

    function setUp() public {
        callee = new Callee();
        caller = new Caller(ICallee(address(callee)));
        vm.deal(address(caller), 10 ether);
    }

    function c() internal view returns (address) {
        return address(caller);
    }

    function test_success() public {
        expectReturn(c(), abi.encodeCall(caller.callOk, (4)), abi.encode(uint256(5)));
        require(callee.stored() == 4, "callee state written");
    }

    // Revert numa chamada de alto nível propaga os mesmos dados (bubbling).
    function test_bubbling() public {
        expectRevert(c(), abi.encodeCall(caller.bubble, ()), errorData("deep"));
        expectPanic(c(), abi.encodeCall(caller.bubblePanic, ()), 0x12);
        expectRevert(c(), abi.encodeCall(caller.bubbleCustom, ()), abi.encodeWithSelector(Callee.Custom.selector, 7));
    }

    function test_tryCatch() public {
        expectReturn(c(), abi.encodeCall(caller.tryError, ()), abi.encode(uint256(1)));
        require(callee.stored() == 0, "callee write rolled back when caught");
        expectReturn(c(), abi.encodeCall(caller.tryPanic, ()), abi.encode(uint256(2)));
        require(caller.code() == 0x12, "panic code");
        expectReturn(c(), abi.encodeCall(caller.tryCustomAll, ()), abi.encode(uint256(3)));
        expectRevert(c(), abi.encodeCall(caller.tryCustomRethrow, ()), abi.encodeWithSelector(Callee.Custom.selector, 7));
        expectReturn(c(), abi.encodeCall(caller.tryEmpty, ()), abi.encode(uint256(4)));
        expectRevert(c(), abi.encodeCall(caller.trySuccessBlockReverts, ()), errorData("in success block"));
    }

    // Valor: transferido antes do código do chamado rodar; saldo insuficiente falha a chamada.
    function test_value() public {
        expectReturn(c(), abi.encodeCall(caller.payTarget, (1 ether)), abi.encode(uint256(1 ether)));
        require(callee.lastValue() == 1 ether, "msg.value");
        expectRevert(c(), abi.encodeCall(caller.payTarget, (100 ether)), "");
        expectReturn(c(), abi.encodeCall(caller.tryPayTarget, (100 ether)), abi.encode(uint256(77)));
        expectRevert(c(), abi.encodeCall(caller.payNonPayable, ()), "");
        expectRevert(c(), abi.encodeCall(caller.getterWithValue, ()), "");
    }

    // Chamada a função view é STATICCALL: escrita no chamado falha (capturável por try).
    function test_staticCall() public {
        expectRevert(c(), abi.encodeCall(caller.staticViolation, ()), "");
        expectReturn(c(), abi.encodeCall(caller.tryStaticViolation, ()), abi.encode(uint256(55)));
    }

    // Getter de array público com índice fora dos limites: revert sem dados (não é Panic 0x32,
    // ao contrário do acesso a array no código do contrato).
    function test_getterOutOfBounds() public {
        expectRevert(c(), abi.encodeCall(caller.getterOutOfBounds, ()), "");
    }

    // Em modo estático, emitir evento e transferir valor também falham.
    function test_staticEmitAndPay() public {
        vm.deal(address(callee), 1 ether);
        expectRevert(c(), abi.encodeCall(caller.staticEmit, ()), "");
        expectRevert(c(), abi.encodeCall(caller.staticPay, ()), "");
    }

    // Falha na decodificação do retorno reverte o chamador e não é capturada por try.
    function test_returnDecoding() public {
        expectRevert(c(), abi.encodeCall(caller.decodeTooWide, ()), "");
        expectRevert(c(), abi.encodeCall(caller.tryDecodeTooWide, ()), "");
        expectRevert(c(), abi.encodeCall(caller.decodeMissing, ()), "");
    }

    // Argumento inválido para o tipo do chamado (enum fora do intervalo) reverte no chamado.
    function test_argumentDecoding() public {
        expectRevert(c(), abi.encodeCall(caller.enumOutOfRange, ()), "");
    }

    // Seletor desconhecido vai para o fallback; sem retorno, a chamada que espera valor reverte.
    function test_fallbackDispatch() public {
        expectRevert(c(), abi.encodeCall(caller.missingFunction, ()), "");
        expectReturn(c(), abi.encodeCall(caller.missingNoReturn, ()), "");
        require(callee.fallbackHits() == 1, "fallback ran once (the reverted one was undone)");
    }

    // Chamada de alto nível a endereço sem código reverte (com ou sem retorno) e try não captura.
    function test_noCode() public {
        expectRevert(c(), abi.encodeCall(caller.callNoCode, (EOA)), "");
        expectRevert(c(), abi.encodeCall(caller.callNoCodeWithReturn, (EOA)), "");
        expectRevert(c(), abi.encodeCall(caller.tryNoCode, (EOA)), "");
    }

    // Chamada de baixo nível com dados vazios: receive, senão fallback; nunca reverte o chamador.
    function test_lowLevel() public {
        expectReturn(c(), abi.encodeCall(caller.lowLevel, (address(callee), 1)), abi.encode(true));
        require(callee.receiveHits() == 1 && callee.fallbackHits() == 0, "receive preferred");
        NonPayableFallback np = new NonPayableFallback();
        expectReturn(c(), abi.encodeCall(caller.lowLevel, (address(np), 0)), abi.encode(true));
        expectReturn(c(), abi.encodeCall(caller.lowLevel, (address(np), 1)), abi.encode(false));
        NoReceive nr = new NoReceive();
        expectReturn(c(), abi.encodeCall(caller.lowLevel, (address(nr), 0)), abi.encode(false));
        uint256 before = EOA.balance;
        expectReturn(c(), abi.encodeCall(caller.lowLevel, (EOA, 2)), abi.encode(true));
        require(EOA.balance == before + 2, "value sent to EOA");
        expectReturn(c(), abi.encodeCall(caller.lowLevel, (EOA, 100 ether)), abi.encode(false));
    }

    // O resultado vai para a variável de estado depois da chamada: a escrita feita pelo chamado
    // (reentrando) é sobrescrita pelo resultado.
    function test_lowLevelStateTarget() public {
        LowState ls = new LowState();
        ls.ping(address(new FlagClearer()));
        require(ls.flag(), "the result is written after the call");
        ls.ping(address(new FlagFailing()));
        require(!ls.flag(), "a failed call writes false");
        ls.ping(EOA);
        require(ls.flag(), "an account without code succeeds");
    }

    function test_selfPay() public {
        uint256 b = address(caller).balance;
        expectReturn(c(), abi.encodeCall(caller.selfPay, ()), abi.encode(b, b));
    }

    function test_constructorCalls() public {
        ConstructorCalls cc = new ConstructorCalls();
        require(cc.lowLevelOk(), "low-level call to self during construction succeeds");
        (bool ok, ) = address(this).call(abi.encodeCall(this.deployHighLevel, ()));
        require(!ok, "this.f() during construction reverts");
        (ok, ) = address(this).call(abi.encodeCall(this.deployTry, ()));
        require(!ok, "try this.f() during construction is not caught");
    }

    function deployHighLevel() external {
        new ConstructorHighLevel();
    }

    function deployTry() external {
        new ConstructorTry();
    }

    // Eventos de uma chamada revertida são descartados.
    function test_eventsRolledBack() public {
        Emitter e = new Emitter();
        EmitCaller ec = new EmitCaller(e);
        vm.recordLogs();
        ec.run();
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 1, "only the event of the successful call remains");
        require(abi.decode(logs[0].data, (uint256)) == 2, "event payload");
    }
}

import {Vm} from "./Base.sol";
