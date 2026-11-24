// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// MyTokenM1 com um bug plantado para o motor PBT (F8): _transfer lê os dois saldos antes de
/// escrever, então transferir para si mesmo cria tokens e quebra o invariante
/// "soma de balanceOf = totalSupply". Contraexemplo mínimo: uma transferência de 1 token para
/// o próprio remetente.
contract MyTokenM1SelfTransfer {
    uint256 public totalSupply;
    address public minter;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    constructor(uint256 initialSupply) {
        minter = msg.sender;
        _mint(msg.sender, initialSupply);
    }

    function transfer(address to, uint256 value) public returns (bool ok) {
        _transfer(msg.sender, to, value);
        return true;
    }

    function approve(address spender, uint256 value) public returns (bool ok) {
        require(spender != address(0), "zero address");
        allowance[msg.sender][spender] = value;
        return true;
    }

    function transferFrom(address from, address to, uint256 value) public returns (bool ok) {
        uint256 allowed = allowance[from][msg.sender];
        require(allowed >= value, "insufficient allowance");
        allowance[from][msg.sender] = allowed - value;
        _transfer(from, to, value);
        return true;
    }

    function mint(address to, uint256 value) public {
        require(msg.sender == minter, "not minter");
        _mint(to, value);
    }

    function _transfer(address from, address to, uint256 value) internal {
        require(to != address(0), "zero address");
        uint256 fromBalance = balanceOf[from];
        uint256 toBalance = balanceOf[to];
        require(fromBalance >= value, "insufficient balance");
        balanceOf[from] = fromBalance - value;
        balanceOf[to] = toBalance + value; // BUG: com from == to, sobrescreve a subtração
    }

    function _mint(address to, uint256 value) internal {
        require(to != address(0), "zero address");
        totalSupply += value;
        balanceOf[to] += value;
    }
}
