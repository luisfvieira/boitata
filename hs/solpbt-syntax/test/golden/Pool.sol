// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

contract Pool {
    struct Position {
        uint256 shares;
        uint32 since;
    }

    event Swapped(address indexed, uint256, uint256, bool);

    error Empty();
    error TooLarge(uint256);

    uint112 public reserveA;
    uint112 public reserveB;
    uint32 public lastUpdate;
    uint256 public kLast;
    uint256 public totalShares;
    mapping(address => Position) public positions;

    function getReserves() public view returns (uint112 a, uint112 b, uint32 t) {
        return (reserveA, reserveB, lastUpdate);
    }

    function ordered(bool aToB) internal view returns (uint256 rIn, uint256 rOut) {
        (uint112 a, uint112 b, uint32 t) = getReserves();
        (rIn, rOut) = (uint256(a), uint256(b));
        if (!aToB) {
            (rIn, rOut) = (rOut, rIn);
        }
    }

    function quote(uint256 amountIn, bool aToB) public view returns (uint256 amountOut, uint256 fee) {
        (uint256 rIn, uint256 rOut) = ordered(aToB);
        if (rIn == 0 || rOut == 0) {
            revert Empty();
        }
        fee = amountIn * 3 / 1000;
        amountOut = (amountIn - fee) * rOut / (rIn + amountIn - fee);
    }

    function deposit(uint112 a, uint112 b) external returns (uint256 minted) {
        minted = uint256(a) + uint256(b);
        (reserveA, reserveB) = (reserveA + a, reserveB + b);
        totalShares += minted;
        positions[msg.sender].shares += minted;
        positions[msg.sender].since = uint32(block.timestamp);
        lastUpdate = uint32(block.timestamp);
        kLast = uint256(reserveA) * uint256(reserveB);
    }

    function swap(uint256 amountIn, bool aToB) external returns (uint256 amountOut) {
        if (amountIn > uint256(type(uint112).max)) {
            revert TooLarge(amountIn);
        }
        (amountOut, ) = quote(amountIn, aToB);
        (uint256 rIn, uint256 rOut) = ordered(aToB);
        (rIn, rOut) = (rIn + amountIn, rOut - amountOut);
        if (rIn > uint256(type(uint112).max)) {
            revert TooLarge(rIn);
        }
        if (aToB) {
            (reserveA, reserveB) = (uint112(rIn), uint112(rOut));
        } else {
            (reserveA, reserveB) = (uint112(rOut), uint112(rIn));
        }
        lastUpdate = uint32(block.timestamp);
        emit Swapped(msg.sender, amountIn, amountOut, aToB);
    }
}

contract Router {
    Pool public pool;
    uint256 public lastOut;
    uint256 public lastFee;

    constructor(Pool p) {
        pool = p;
    }

    function preview(uint256 amountIn, bool aToB) external returns (uint256 r) {
        (lastOut, lastFee) = pool.quote(amountIn, aToB);
        return lastOut;
    }

    function reservesSum() external view returns (uint256 total) {
        (uint112 a, uint112 b, uint32 t) = pool.getReserves();
        total = uint256(a) + uint256(b);
    }

    function sharesOf(address who) external view returns (uint256 r) {
        (uint256 s, uint32 since) = pool.positions(who);
        return s;
    }
}

contract PoolTest {
    Pool public pool;

    constructor(Pool p) {
        pool = p;
    }

    function invariant_kNeverDecreases() external view returns (bool r) {
        (uint112 a, uint112 b, uint32 t) = pool.getReserves();
        uint256 k = pool.kLast();
        return uint256(a) * uint256(b) >= k;
    }
}
