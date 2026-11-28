// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Invariantes em Solidity e o atacante gerado (F8, ADR 0023): os bancos de examples/Bank.sol,
/// sem o atacante escrito à mão, e um contrato de teste. O motor gera um atacante a partir da
/// interface do banco, que reentra em withdraw a partir de receive.

interface IBank {
    function deposit() external payable;
    function withdraw() external;
    function balances(address account) external view returns (uint256);
}

/// Versão correta: zera o saldo antes da chamada externa (checks-effects-interactions).
contract Bank {
    mapping(address => uint256) public balances;

    error NothingToWithdraw();
    error TransferFailed();

    function deposit() public payable {
        balances[msg.sender] += msg.value;
    }

    function withdraw() public {
        uint256 amount = balances[msg.sender];
        if (amount == 0) revert NothingToWithdraw();
        balances[msg.sender] = 0;
        (bool ok, ) = msg.sender.call{value: amount}("");
        if (!ok) revert TransferFailed();
    }
}

/// Versão vulnerável: zera o saldo depois da chamada externa.
contract VulnerableBank {
    mapping(address => uint256) public balances;

    error NothingToWithdraw();
    error TransferFailed();

    function deposit() public payable {
        balances[msg.sender] += msg.value;
    }

    function withdraw() public {
        uint256 amount = balances[msg.sender];
        if (amount == 0) revert NothingToWithdraw();
        (bool ok, ) = msg.sender.call{value: amount}("");
        if (!ok) revert TransferFailed();
        balances[msg.sender] = 0;
    }
}

contract BankSolvencyTest {
    address constant A1 = address(uint160(0x10000));
    address constant A2 = address(uint160(0x20000));
    address constant A3 = address(uint160(0x30000));

    IBank public immutable bank;

    constructor(IBank b) {
        bank = b;
    }

    /// O banco guarda pelo menos o que deve aos atores.
    function invariant_solvent() public view returns (bool) {
        return address(bank).balance >= bank.balances(A1) + bank.balances(A2) + bank.balances(A3);
    }
}
