// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Memória (incremento 3b da F3b, ADR 0012): locais e parâmetros em memory, retorno em
/// memory de uma função interna, construtor de struct, new, cópias entre storage e memória,
/// compartilhamento de referências e delete em memória. Os resultados esperados estão em
/// hs/solpbt-core/test e, confirmados no EVM, em tests/semantica/test/ExamplesF3b.t.sol.
contract Ledger {
    struct Entry {
        address who;
        uint64 amount;
        uint8[2] tags;
    }

    Entry[] internal entries;
    Entry internal best;

    function make(uint64 amount, uint8 tag) internal view returns (Entry memory e) {
        e.who = msg.sender;
        e.amount = amount;
        e.tags[0] = tag;
    }

    function record(uint64 amount, uint8 tag) public {
        Entry memory e = make(amount, tag);
        entries.push(e);
        if (e.amount > best.amount) {
            best = e;
        }
    }

    function total() public view returns (uint256 sum) {
        Entry[] memory all = entries;
        uint256 i = 0;
        while (i < all.length) {
            sum += all[i].amount;
            i += 1;
        }
    }

    function bump(Entry memory e, uint64 by) internal pure {
        e.amount += by;
    }

    function boosted(uint256 i, uint64 by) public view returns (uint64) {
        Entry memory e = entries[i];
        bump(e, by);
        return e.amount;
    }

    function amountOf(uint256 i) public view returns (uint64) {
        return entries[i].amount;
    }

    function tagSum(uint256 n) public view returns (uint256 s) {
        uint8[] memory tags = new uint8[](n);
        uint256 i = 0;
        while (i < n && i < entries.length) {
            tags[i] = entries[i].tags[0];
            i += 1;
        }
        i = 0;
        while (i < tags.length) {
            s += tags[i];
            i += 1;
        }
    }

    function aliasing(uint64 a) public pure returns (uint64) {
        uint8[2] memory t;
        t[0] = 7;
        Entry memory x = Entry(address(0), a, t);
        Entry memory y = x;
        y.amount += 1;
        t[1] = 9;
        delete y.tags;
        return x.amount + x.tags[0] + t[1];
    }

    function bestAmount() public view returns (uint64) {
        return best.amount;
    }

    function bestWho() public view returns (address) {
        return best.who;
    }

    function resetBest() public {
        delete best;
    }

    function count() public view returns (uint256) {
        return entries.length;
    }
}

/// Contrato de teste (F11b): `boitata test examples/Ledger.sol` confere o invariante depois de
/// cada passo.
contract LedgerTest {
    Ledger public immutable ledger;

    constructor(Ledger l) {
        ledger = l;
    }

    /// total, que copia as entradas para a memória, soma o mesmo que as leituras uma a uma.
    function invariant_totalMatches() public view returns (bool) {
        uint256 n = ledger.count();
        uint256 sum = 0;
        uint256 i = 0;
        while (i < n) {
            sum += ledger.amountOf(i);
            i += 1;
        }
        return ledger.total() == sum;
    }
}
