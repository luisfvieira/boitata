// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Invariantes em Solidity (F8, ADR 0023): o MyTokenM1 com o bug da transferência para si mesmo
/// (examples/MyTokenM1SelfTransfer.sol) e um contrato de teste com uma função invariant_*, que o
/// motor confere depois de cada passo. Os atores padrão do motor são 0x10000, 0x20000 e 0x30000.
contract MyTokenM1SelfTransfer {
    uint256 public totalSupply;
    address public minter;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    /// @custom:boitata-args 100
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

contract TokenSupplyTest {
    address constant A1 = address(uint160(0x10000));
    address constant A2 = address(uint160(0x20000));
    address constant A3 = address(uint160(0x30000));

    MyTokenM1SelfTransfer public immutable token;

    constructor(MyTokenM1SelfTransfer t) {
        token = t;
    }

    /// Os atores nunca têm mais tokens do que o total emitido.
    function invariant_actorsWithinSupply() public view returns (bool) {
        return token.balanceOf(A1) + token.balanceOf(A2) + token.balanceOf(A3) <= token.totalSupply();
    }
}
