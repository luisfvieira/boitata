// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Estudo de caso da F11b: um banco com depósitos em ether, saques com taxa de 1% e as taxas
/// recolhidas pelo dono. A versão correta segue checks-effects-interactions; as variantes têm,
/// cada uma, um defeito conhecido. O contrato de teste BankTest recebe o banco pelo construtor
/// (interface IBank), e a CLI roda uma campanha para cada implementação:
///
///   solpbt test case-studies/Bank.sol
///
/// A reentrância fica com o atacante gerado pelo motor (ADR 0023), que reentra em withdraw a
/// partir do receive; o teste não traz atacante escrito à mão.

interface IBank {
    function deposit() external payable;
    function withdraw(uint256 amount) external;
    function collectFees() external;
    function balances(address account) external view returns (uint256);
    function fees() external view returns (uint256);
    function owner() external view returns (address);
}

/// Versão correta.
contract Bank {
    uint256 public constant FEE_BPS = 100;

    address public immutable owner;
    uint256 public fees;
    mapping(address => uint256) public balances;

    event Deposit(address indexed account, uint256 amount);
    event Withdrawal(address indexed account, uint256 amount, uint256 fee);

    error InsufficientBalance(uint256 balance, uint256 amount);
    error NotOwner(address caller);
    error TransferFailed();

    constructor() {
        owner = msg.sender;
    }

    function deposit() external payable {
        balances[msg.sender] += msg.value;
        emit Deposit(msg.sender, msg.value);
    }

    function withdraw(uint256 amount) external {
        uint256 balance = balances[msg.sender];
        if (balance < amount) revert InsufficientBalance(balance, amount);
        balances[msg.sender] = balance - amount;
        uint256 fee = amount * FEE_BPS / 10000;
        fees += fee;
        (bool ok, ) = msg.sender.call{value: amount - fee}("");
        if (!ok) revert TransferFailed();
        emit Withdrawal(msg.sender, amount, fee);
    }

    function collectFees() external {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        uint256 amount = fees;
        fees = 0;
        (bool ok, ) = msg.sender.call{value: amount}("");
        if (!ok) revert TransferFailed();
    }
}

/// Variante com reentrância: withdraw grava o saldo depois de pagar, e quem recebe reentra em
/// withdraw e saca de novo o mesmo saldo.
contract BankReentrant {
    uint256 public constant FEE_BPS = 100;

    address public immutable owner;
    uint256 public fees;
    mapping(address => uint256) public balances;

    event Deposit(address indexed account, uint256 amount);
    event Withdrawal(address indexed account, uint256 amount, uint256 fee);

    error InsufficientBalance(uint256 balance, uint256 amount);
    error NotOwner(address caller);
    error TransferFailed();

    constructor() {
        owner = msg.sender;
    }

    function deposit() external payable {
        balances[msg.sender] += msg.value;
        emit Deposit(msg.sender, msg.value);
    }

    function withdraw(uint256 amount) external {
        uint256 balance = balances[msg.sender];
        if (balance < amount) revert InsufficientBalance(balance, amount);
        uint256 fee = amount * FEE_BPS / 10000;
        (bool ok, ) = msg.sender.call{value: amount - fee}("");
        if (!ok) revert TransferFailed();
        // BUG: os efeitos vêm depois da chamada externa.
        balances[msg.sender] = balance - amount;
        fees += fee;
        emit Withdrawal(msg.sender, amount, fee);
    }

    function collectFees() external {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        uint256 amount = fees;
        fees = 0;
        (bool ok, ) = msg.sender.call{value: amount}("");
        if (!ok) revert TransferFailed();
    }
}

/// Variante com underflow em unchecked: withdraw confere a quantia contra o ether do banco, não
/// contra o saldo de quem saca, e subtrai sem conferência. Quem não tem saldo saca o ether dos
/// outros, e o seu saldo dá a volta.
contract BankUnchecked {
    uint256 public constant FEE_BPS = 100;

    address public immutable owner;
    uint256 public fees;
    mapping(address => uint256) public balances;

    event Deposit(address indexed account, uint256 amount);
    event Withdrawal(address indexed account, uint256 amount, uint256 fee);

    error InsufficientBalance(uint256 balance, uint256 amount);
    error NotOwner(address caller);
    error TransferFailed();

    constructor() {
        owner = msg.sender;
    }

    function deposit() external payable {
        balances[msg.sender] += msg.value;
        emit Deposit(msg.sender, msg.value);
    }

    function withdraw(uint256 amount) external {
        uint256 balance = balances[msg.sender];
        // BUG: confere o ether do banco, não o saldo de quem saca.
        if (address(this).balance < amount) revert InsufficientBalance(address(this).balance, amount);
        unchecked {
            balances[msg.sender] = balance - amount;
        }
        uint256 fee = amount * FEE_BPS / 10000;
        fees += fee;
        (bool ok, ) = msg.sender.call{value: amount - fee}("");
        if (!ok) revert TransferFailed();
        emit Withdrawal(msg.sender, amount, fee);
    }

    function collectFees() external {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        uint256 amount = fees;
        fees = 0;
        (bool ok, ) = msg.sender.call{value: amount}("");
        if (!ok) revert TransferFailed();
    }
}

/// Variante sem controle de acesso: collectFees não confere o dono e paga as taxas a quem chama.
contract BankOpenFees {
    uint256 public constant FEE_BPS = 100;

    address public immutable owner;
    uint256 public fees;
    mapping(address => uint256) public balances;

    event Deposit(address indexed account, uint256 amount);
    event Withdrawal(address indexed account, uint256 amount, uint256 fee);

    error InsufficientBalance(uint256 balance, uint256 amount);
    error NotOwner(address caller);
    error TransferFailed();

    constructor() {
        owner = msg.sender;
    }

    function deposit() external payable {
        balances[msg.sender] += msg.value;
        emit Deposit(msg.sender, msg.value);
    }

    function withdraw(uint256 amount) external {
        uint256 balance = balances[msg.sender];
        if (balance < amount) revert InsufficientBalance(balance, amount);
        balances[msg.sender] = balance - amount;
        uint256 fee = amount * FEE_BPS / 10000;
        fees += fee;
        (bool ok, ) = msg.sender.call{value: amount - fee}("");
        if (!ok) revert TransferFailed();
        emit Withdrawal(msg.sender, amount, fee);
    }

    function collectFees() external {
        // BUG: falta conferir que msg.sender é o dono.
        uint256 amount = fees;
        fees = 0;
        (bool ok, ) = msg.sender.call{value: amount}("");
        if (!ok) revert TransferFailed();
    }
}

/// Contrato de teste: as verificações valem para qualquer implementação de IBank. O dono do
/// banco é o primeiro ator, que o implanta; o contrato de teste nunca é o dono.
contract BankTest {
    address constant A1 = address(uint160(0x10000));
    address constant A2 = address(uint160(0x20000));
    address constant A3 = address(uint160(0x30000));

    IBank public immutable bank;

    constructor(IBank b) {
        bank = b;
    }

    receive() external payable {}

    /// O banco guarda pelo menos o que deve: os saldos dos atores e do teste e as taxas.
    function invariant_solvent() public view returns (bool) {
        uint256 owed = bank.balances(A1) + bank.balances(A2) + bank.balances(A3);
        owed += bank.balances(address(this)) + bank.fees();
        return address(bank).balance >= owed;
    }

    /// Só o dono recolhe as taxas: a chamada do contrato de teste reverte.
    function strangerCollects() public {
        try bank.collectFees() {
            assert(false);
        } catch {}
    }
}
