// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// MyTokenM1 com um bug plantado para o motor PBT (F8): _transfer não confere o saldo e
/// subtrai dentro de unchecked, então o saldo do remetente dá a volta e quebra o invariante
/// "soma de balanceOf = totalSupply". Contraexemplo mínimo: uma única transferência de mais do
/// que o saldo do remetente.
contract MyTokenM1Unchecked {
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
        unchecked {
            balanceOf[from] = balanceOf[from] - value; // BUG: sem conferir o saldo, dá a volta
            balanceOf[to] = balanceOf[to] + value;
        }
    }

    function _mint(address to, uint256 value) internal {
        require(to != address(0), "zero address");
        totalSupply += value;
        balanceOf[to] += value;
    }
}
