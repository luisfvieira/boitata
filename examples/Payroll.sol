// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Valores profundos na fronteira ABI (incremento 3c da F3b, ADR 0013): parâmetros e retornos
/// em memory em funções públicas e no construtor, e o getter de uma struct, que devolve um
/// campo struct por inteiro e omite os arrays. Os resultados esperados estão em
/// hs/solpbt-core/test e, confirmados no EVM, em tests/semantica/test/ExamplesF3b.t.sol.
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

    function lastPayment() public view returns (Payment memory) {
        return stats.last;
    }

    function history() public view returns (uint64[] memory) {
        return stats.history;
    }

    function pick(uint64[] memory xs, uint8[2] memory idx) public pure returns (uint64[2] memory out) {
        out[0] = xs[idx[0]];
        out[1] = xs[idx[1]];
    }
}
