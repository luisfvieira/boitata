// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Chamadas externas de alto nível (incremento 8a da F3b, ADR 0018): uma interface, tipos de
/// contrato em variáveis imutáveis e parâmetros, conversão de address para interface, chamadas
/// com valor, getters chamados como funções externas (STATICCALL), this.f(), um erro
/// customizado propagado pelo chamador e reentrância. O cofre atualiza o saldo antes de pagar
/// (efeitos antes da interação), e a tentativa de reentrada do Attacker reverte. Os resultados
/// esperados estão em hs/solpbt-core/test e, confirmados no EVM, em
/// tests/semantica/test/ExamplesF3b.t.sol; o motor PBT encontra a variante com a ordem trocada
/// (hs/solpbt-pbt/test).
interface IReceiver {
    function onWithdraw(uint256 amount) external payable;
}

contract Vault {
    mapping(address => uint256) public balances;
    uint256 public totalDeposits;

    error Insufficient(uint256 balance, uint256 amount);

    event Withdrawn(address indexed who, uint256 amount);

    function deposit() external payable {
        balances[msg.sender] += msg.value;
        totalDeposits += msg.value;
    }

    /// Paga pelo gancho do chamador, que precisa ser um contrato.
    function withdraw(uint256 amount) external {
        uint256 b = balances[msg.sender];
        if (b < amount) revert Insufficient(b, amount);
        balances[msg.sender] = b - amount;
        totalDeposits -= amount;
        IReceiver(msg.sender).onWithdraw{value: amount}(amount);
        emit Withdrawn(msg.sender, amount);
    }

    function held() external view returns (uint256) {
        return address(this).balance;
    }
}

contract Saver {
    Vault public immutable vault;
    uint256 public received;

    constructor(Vault v) {
        vault = v;
    }

    function save() external payable {
        vault.deposit{value: msg.value}();
    }

    function take(uint256 amount) external {
        vault.withdraw(amount);
    }

    function onWithdraw(uint256 amount) external payable {
        received += msg.value;
    }

    function saved() external view returns (uint256) {
        return vault.balances(address(this));
    }

    function savedViaThis() external view returns (uint256) {
        return this.saved();
    }
}

contract Attacker {
    Vault public immutable vault;
    uint256 public reentries;
    uint256 public stolen;

    constructor(Vault v) {
        vault = v;
    }

    function attack() external payable {
        vault.deposit{value: msg.value}();
        vault.withdraw(msg.value);
    }

    /// Saca de novo, uma vez, de dentro do pagamento.
    function onWithdraw(uint256 amount) external payable {
        stolen += msg.value;
        if (reentries == 0) {
            reentries += 1;
            vault.withdraw(amount);
        }
    }
}

/// Contrato de teste (F11b): `boitata test examples/Vault.sol` implanta o cofre, o Saver e o
/// Attacker e confere os invariantes depois de cada passo.
contract VaultTest {
    address constant A1 = address(uint160(0x10000));
    address constant A2 = address(uint160(0x20000));
    address constant A3 = address(uint160(0x30000));

    Vault public immutable vault;
    Saver public immutable saver;
    Attacker public immutable attacker;

    constructor(Vault v, Saver s, Attacker a) {
        vault = v;
        saver = s;
        attacker = a;
    }

    /// O cofre guarda pelo menos o total depositado.
    function invariant_solvent() public view returns (bool) {
        return vault.held() >= vault.totalDeposits();
    }

    /// Os saldos conhecidos cabem no total depositado.
    function invariant_balancesWithinDeposits() public view returns (bool) {
        uint256 sum = vault.balances(A1) + vault.balances(A2) + vault.balances(A3);
        sum += vault.balances(address(saver)) + vault.balances(address(attacker));
        return sum <= vault.totalDeposits();
    }
}
