// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

contract Payroll {
    struct Payment {
        address to;
        uint64 amount;
    }
    struct Stats {
        uint32 batches;
        uint64 paid;
        Payment last;
        uint64[] history;
    }

    mapping(address => uint64) public balanceOf;
    Stats public stats;

    constructor(Payment memory first) {
        pay(first);
    }

    function pay(Payment memory p) internal {
        balanceOf[p.to] += p.amount;
        stats.paid += p.amount;
        stats.last = p;
        stats.history.push(p.amount);
    }

    function payBatch(Payment[] memory ps) public returns (uint64 total) {
        uint256 i = 0;
        while (i < ps.length) {
            pay(ps[i]);
            total += ps[i].amount;
            i += 1;
        }
        stats.batches += 1;
    }

    function split(address[] memory tos, uint64 amount) public returns (Payment[] memory ps) {
        ps = new Payment[](tos.length);
        uint64 share = amount / uint64(tos.length);
        uint256 i = 0;
        while (i < tos.length) {
            ps[i] = Payment(tos[i], share);
            pay(ps[i]);
            i += 1;
        }
    }

    function lastPayment() public view returns (Payment memory r) {
        return stats.last;
    }

    function history() public view returns (uint64[] memory r) {
        return stats.history;
    }

    function pick(uint64[] memory xs, uint8[2] memory idx) public pure returns (uint64[2] memory out) {
        out[0] = xs[uint256(idx[0])];
        out[1] = xs[uint256(idx[1])];
    }
}
