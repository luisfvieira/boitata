// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Constantes e imutáveis (incremento 5 da F3b, ADR 0015): uma constante pública (com getter),
/// constantes que dependem de outras (uma divisão avaliada na compilação, um deslocamento),
/// uma constante usada num bloco unchecked, imutáveis atribuídas no construtor (uma delas de
/// novo num desvio) e uma imutável com inicializador. Os resultados esperados estão em
/// hs/solpbt-core/test e, confirmados no EVM, em tests/semantica/test/ExamplesF3b.t.sol.
contract FeeVault {
    uint16 public constant BPS = 10_000;
    uint16 constant MAX_FEE = BPS / 20;
    uint64 constant CAP = 2 ** 40;
    uint64 constant MIN_DEPOSIT = CAP >> 30;

    address public immutable owner;
    uint16 public immutable fee;
    uint64 public immutable cap;
    uint256 public immutable deployedAt = block.timestamp;

    mapping(address => uint64) public balances;
    uint64 public collected;
    uint64 public total;

    error FeeTooHigh(uint16 fee, uint16 max);
    error BelowMinimum(uint64 amount);
    error OverCap(uint64 total, uint64 cap);

    event Deposited(address indexed who, uint64 net, uint64 fee);

    constructor(uint16 fee_, uint64 cap_) {
        if (fee_ > MAX_FEE) revert FeeTooHigh(fee_, MAX_FEE);
        owner = msg.sender;
        fee = fee_;
        cap = CAP;
        if (cap_ != 0 && cap_ < CAP) cap = cap_;
    }

    function quote(uint64 amount) public view returns (uint64) {
        return uint64(uint256(amount) * fee / BPS);
    }

    function deposit(uint64 amount) public {
        if (amount < MIN_DEPOSIT) revert BelowMinimum(amount);
        uint64 f = quote(amount);
        if (total + amount > cap) revert OverCap(total + amount, cap);
        balances[msg.sender] += amount - f;
        collected += f;
        total += amount;
        emit Deposited(msg.sender, amount - f, f);
    }

    function withdrawFees() public returns (uint64 amount) {
        require(msg.sender == owner, "not owner");
        amount = collected;
        collected = 0;
    }

    function wrapped() public pure returns (uint16) {
        unchecked {
            return BPS * 7;
        }
    }
}

/// Contrato de teste (F11b): `boitata test examples/FeeVault.sol` confere os invariantes depois
/// de cada passo.
contract FeeVaultTest {
    address constant A1 = address(uint160(0x10000));
    address constant A2 = address(uint160(0x20000));
    address constant A3 = address(uint160(0x30000));

    FeeVault public immutable vault;

    constructor(FeeVault v) {
        vault = v;
    }

    /// Os saldos dos atores e as taxas não passam do total depositado.
    function invariant_accounted() public view returns (bool) {
        uint256 sum = uint256(vault.balances(A1)) + vault.balances(A2) + vault.balances(A3);
        return sum + vault.collected() <= vault.total();
    }

    /// O total depositado respeita o teto.
    function invariant_withinCap() public view returns (bool) {
        return vault.total() <= vault.cap();
    }
}
