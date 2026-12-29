// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// MyToken reduzido ao fragmento do marco M1 (ADR 0006): uint256, address,
/// bool, mapping, require com mensagem literal, funções e chamadas internas.
/// Sem eventos, erros customizados, string, constant nem immutable.
/// Invariante esperado: a soma de balanceOf é sempre igual a totalSupply.
contract MyTokenM1 {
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
        uint256 available = balanceOf[from];
        require(available >= value, "insufficient balance");
        balanceOf[from] = available - value;
        balanceOf[to] += value;
    }

    function _mint(address to, uint256 value) internal {
        require(to != address(0), "zero address");
        totalSupply += value;
        balanceOf[to] += value;
    }
}

/// Contrato de teste (F11b): `boitata test examples/MyTokenM1.sol` confere o invariante depois de
/// cada passo.
contract MyTokenM1Test {
    address constant A1 = address(uint160(0x10000));
    address constant A2 = address(uint160(0x20000));
    address constant A3 = address(uint160(0x30000));

    MyTokenM1 public immutable token;

    constructor(MyTokenM1 t) {
        token = t;
    }

    /// Os atores nunca têm mais tokens do que o total emitido.
    function invariant_actorsWithinSupply() public view returns (bool) {
        return token.balanceOf(A1) + token.balanceOf(A2) + token.balanceOf(A3) <= token.totalSupply();
    }
}
