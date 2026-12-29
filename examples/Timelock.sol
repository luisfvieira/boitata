// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Modificadores (incremento 6 da F3b, ADR 0016): guardas com erros customizados, uma trava
/// ligada e desligada em volta do _, código depois do _ que roda mesmo quando o corpo faz
/// return, um return no modificador que pula o corpo, uma local do modificador que sobrevive ao
/// corpo, um modificador numa função interna, argumentos que leem parâmetros e um modificador
/// no construtor. Os resultados esperados estão em hs/solpbt-core/test e, confirmados no EVM,
/// em tests/semantica/test/ExamplesF3b.t.sol.
contract Timelock {
    address public owner = msg.sender;
    bool public paused;
    bool private locked;
    uint64 public delay;
    mapping(address => uint256) public balances;
    mapping(address => uint256) public unlockAt;
    uint256 public total;
    uint256 public ops;

    error NotOwner(address caller);
    error Paused();
    error TooEarly(uint256 time, uint256 unlock);

    event Deposited(address indexed who, uint256 amount, uint256 unlock);
    event Withdrawn(address indexed who, uint256 amount);

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier whenNotPaused() {
        if (paused) revert Paused();
        _;
    }

    modifier nonReentrant() {
        require(!locked, "reentrant");
        locked = true;
        _;
        locked = false;
    }

    /// Conta as operações: o código depois do _ roda mesmo quando o corpo faz return.
    modifier counted() {
        _;
        ops += 1;
    }

    /// Quantia zero não faz nada: o corpo é pulado e a função devolve os valores padrão.
    modifier skipZero(uint256 amount) {
        if (amount == 0) return;
        _;
    }

    /// O total muda exatamente pela quantia: confere depois do corpo, com uma local de antes.
    modifier changesTotal(uint256 amount, bool up) {
        uint256 before = total;
        _;
        if (up) {
            require(total == before + amount, "total");
        } else {
            require(total + amount == before, "total");
        }
    }

    modifier validDelay(uint64 d) {
        require(d <= 1000000, "delay");
        _;
    }

    constructor(uint64 delay_) validDelay(delay_) {
        delay = delay_;
    }

    function deposit(uint256 amount)
        external
        whenNotPaused
        nonReentrant
        skipZero(amount)
        changesTotal(amount, true)
        counted
        returns (uint256 unlock)
    {
        unlock = block.timestamp + delay;
        balances[msg.sender] += amount;
        unlockAt[msg.sender] = unlock;
        total += amount;
        emit Deposited(msg.sender, amount, unlock);
    }

    function withdraw() external whenNotPaused nonReentrant counted returns (uint256 amount) {
        amount = balances[msg.sender];
        if (amount == 0) return 0;
        if (block.timestamp < unlockAt[msg.sender]) revert TooEarly(block.timestamp, unlockAt[msg.sender]);
        debit(msg.sender, amount);
        emit Withdrawn(msg.sender, amount);
    }

    function debit(address who, uint256 amount) internal changesTotal(amount, false) {
        balances[who] -= amount;
        total -= amount;
    }

    function setPaused(bool p) external onlyOwner {
        paused = p;
    }

    function setDelay(uint64 d) external onlyOwner validDelay(d) {
        delay = d;
    }
}

/// Contrato de teste (F11b): `boitata test examples/Timelock.sol` confere o invariante depois de
/// cada passo.
contract TimelockTest {
    address constant A1 = address(uint160(0x10000));
    address constant A2 = address(uint160(0x20000));
    address constant A3 = address(uint160(0x30000));

    Timelock public immutable timelock;

    constructor(Timelock t) {
        timelock = t;
    }

    /// Os saldos dos atores cabem no total guardado.
    function invariant_balancesWithinTotal() public view returns (bool) {
        return timelock.balances(A1) + timelock.balances(A2) + timelock.balances(A3) <= timelock.total();
    }
}
