// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Exemplo do tutorial (docs/tutorial/01-solidity.md): um cofre de poupança com depósitos
/// travados por um prazo e uma taxa no saque. A versão correta e duas variantes com defeito
/// implementam ISavings, e o contrato de teste SavingsTest recebe o cofre pelo construtor. A CLI
/// roda uma campanha para cada implementação:
///
///   cd docs/tutorial/solidity && boitata test

interface ISavings {
    function deposit() external payable;
    function withdraw() external;
    function balances(address account) external view returns (uint256);
    function fee(uint256 amount) external view returns (uint256);
}

/// Versão correta.
contract Savings {
    uint256 public immutable lockTime;
    uint256 public immutable feeBps;
    mapping(address => uint256) public balances;
    mapping(address => uint256) public unlockAt;

    error Locked(uint256 unlockAt);
    error NothingToWithdraw();
    error TransferFailed();

    /// @custom:boitata-args 1 days, 50
    constructor(uint256 lock, uint256 bps) {
        require(bps <= 10000, "taxa acima de 100%");
        lockTime = lock;
        feeBps = bps;
    }

    function deposit() external payable {
        balances[msg.sender] += msg.value;
        unlockAt[msg.sender] = block.timestamp + lockTime;
    }

    function fee(uint256 amount) public view returns (uint256) {
        return amount * feeBps / 10000;
    }

    function withdraw() external {
        uint256 amount = balances[msg.sender];
        if (amount == 0) revert NothingToWithdraw();
        if (block.timestamp < unlockAt[msg.sender]) revert Locked(unlockAt[msg.sender]);
        balances[msg.sender] = 0;
        (bool ok, ) = msg.sender.call{value: amount - fee(amount)}("");
        if (!ok) revert TransferFailed();
    }
}

/// BUG: zera o saldo depois de pagar; quem recebe pode reentrar em withdraw.
contract SavingsReentrant {
    uint256 public immutable lockTime;
    uint256 public immutable feeBps;
    mapping(address => uint256) public balances;
    mapping(address => uint256) public unlockAt;

    error Locked(uint256 unlockAt);
    error NothingToWithdraw();
    error TransferFailed();

    /// @custom:boitata-args 1 days, 50
    constructor(uint256 lock, uint256 bps) {
        require(bps <= 10000, "taxa acima de 100%");
        lockTime = lock;
        feeBps = bps;
    }

    function deposit() external payable {
        balances[msg.sender] += msg.value;
        unlockAt[msg.sender] = block.timestamp + lockTime;
    }

    function fee(uint256 amount) public view returns (uint256) {
        return amount * feeBps / 10000;
    }

    function withdraw() external {
        uint256 amount = balances[msg.sender];
        if (amount == 0) revert NothingToWithdraw();
        if (block.timestamp < unlockAt[msg.sender]) revert Locked(unlockAt[msg.sender]);
        (bool ok, ) = msg.sender.call{value: amount - fee(amount)}("");
        if (!ok) revert TransferFailed();
        balances[msg.sender] = 0;
    }
}

/// BUG: calcula a taxa em unchecked; com um valor grande, a multiplicação dá a volta.
contract SavingsUncheckedFee {
    uint256 public immutable lockTime;
    uint256 public immutable feeBps;
    mapping(address => uint256) public balances;
    mapping(address => uint256) public unlockAt;

    error Locked(uint256 unlockAt);
    error NothingToWithdraw();
    error TransferFailed();

    /// @custom:boitata-args 1 days, 50
    constructor(uint256 lock, uint256 bps) {
        require(bps <= 10000, "taxa acima de 100%");
        lockTime = lock;
        feeBps = bps;
    }

    function deposit() external payable {
        balances[msg.sender] += msg.value;
        unlockAt[msg.sender] = block.timestamp + lockTime;
    }

    function fee(uint256 amount) public view returns (uint256) {
        unchecked {
            return amount * feeBps / 10000;
        }
    }

    function withdraw() external {
        uint256 amount = balances[msg.sender];
        if (amount == 0) revert NothingToWithdraw();
        if (block.timestamp < unlockAt[msg.sender]) revert Locked(unlockAt[msg.sender]);
        balances[msg.sender] = 0;
        (bool ok, ) = msg.sender.call{value: amount - fee(amount)}("");
        if (!ok) revert TransferFailed();
    }
}

contract SavingsTest {
    address constant A1 = address(uint160(0x10000));
    address constant A2 = address(uint160(0x20000));
    address constant A3 = address(uint160(0x30000));

    ISavings public immutable savings;

    constructor(ISavings s) {
        savings = s;
    }

    /// O cofre guarda pelo menos o que deve aos atores.
    function invariant_solvent() public view returns (bool) {
        uint256 owed = savings.balances(A1) + savings.balances(A2) + savings.balances(A3);
        return address(savings).balance >= owed;
    }

    /// A taxa nunca passa do valor sacado (sem retorno: quebra revertendo).
    function invariant_feeBounded() public view {
        require(savings.fee(1 ether) <= 1 ether);
    }

    /// Sacar mais nunca custa uma taxa menor.
    function property_feeMonotonic(uint256 a, uint256 b) public view returns (bool) {
        require(a <= b);
        return savings.fee(a) <= savings.fee(b);
    }
}
