// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

/// Uma reserva de troca entre dois saldos contábeis, com taxa de 0,3% (F13b,
/// ADR 0032): funções com vários retornos, desestruturação de chamadas internas
/// e externas e de tuplas, componentes omitidos e `return` de tupla.
contract Pool {
    struct Position {
        uint256 shares;
        uint32 since;
    }

    uint112 public reserveA;
    uint112 public reserveB;
    uint32 public lastUpdate;
    uint256 public kLast;
    uint256 public totalShares;
    mapping(address => Position) public positions;

    event Swapped(address indexed who, uint256 amountIn, uint256 amountOut, bool aToB);

    error Empty();
    error TooLarge(uint256 amount);

    function getReserves() public view returns (uint112, uint112, uint32) {
        return (reserveA, reserveB, lastUpdate);
    }

    /// As reservas na ordem da troca: a de entrada e a de saída.
    function ordered(bool aToB) internal view returns (uint256 rIn, uint256 rOut) {
        (uint112 a, uint112 b, ) = getReserves();
        (rIn, rOut) = (a, b);
        if (!aToB) (rIn, rOut) = (rOut, rIn);
    }

    /// A quantia recebida por `amountIn` e a taxa cobrada.
    function quote(uint256 amountIn, bool aToB) public view returns (uint256 amountOut, uint256 fee) {
        (uint256 rIn, uint256 rOut) = ordered(aToB);
        if (rIn == 0 || rOut == 0) revert Empty();
        fee = amountIn * 3 / 1000;
        amountOut = (amountIn - fee) * rOut / (rIn + amountIn - fee);
    }

    function deposit(uint112 a, uint112 b) external returns (uint256 minted) {
        minted = uint256(a) + b;
        (reserveA, reserveB) = (reserveA + a, reserveB + b);
        totalShares += minted;
        positions[msg.sender].shares += minted;
        positions[msg.sender].since = uint32(block.timestamp);
        lastUpdate = uint32(block.timestamp);
        kLast = uint256(reserveA) * reserveB;
    }

    function swap(uint256 amountIn, bool aToB) external returns (uint256 amountOut) {
        if (amountIn > type(uint112).max) revert TooLarge(amountIn);
        (amountOut, ) = quote(amountIn, aToB);
        (uint256 rIn, uint256 rOut) = ordered(aToB);
        (rIn, rOut) = (rIn + amountIn, rOut - amountOut);
        if (rIn > type(uint112).max) revert TooLarge(rIn);
        if (aToB) (reserveA, reserveB) = (uint112(rIn), uint112(rOut));
        else (reserveA, reserveB) = (uint112(rOut), uint112(rIn));
        lastUpdate = uint32(block.timestamp);
        emit Swapped(msg.sender, amountIn, amountOut, aToB);
    }
}

/// Consulta a reserva por chamadas externas com vários retornos.
contract Router {
    Pool public pool;
    uint256 public lastOut;
    uint256 public lastFee;

    constructor(Pool p) {
        pool = p;
    }

    function preview(uint256 amountIn, bool aToB) external returns (uint256) {
        (lastOut, lastFee) = pool.quote(amountIn, aToB);
        return lastOut;
    }

    function reservesSum() external view returns (uint256 total) {
        (uint112 a, uint112 b, ) = pool.getReserves();
        total = uint256(a) + b;
    }

    function sharesOf(address who) external view returns (uint256) {
        (uint256 s, ) = pool.positions(who);
        return s;
    }
}

contract PoolTest {
    Pool public pool;

    constructor(Pool p) {
        pool = p;
    }

    /// O produto das reservas nunca fica abaixo do registrado no último depósito.
    function invariant_kNeverDecreases() external view returns (bool) {
        (uint112 a, uint112 b, ) = pool.getReserves();
        return uint256(a) * b >= pool.kLast();
    }
}
