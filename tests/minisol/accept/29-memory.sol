// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Memória (incremento 3b, ADR 0012): ler e escrever em memória numa função pure; e, numa
// função pure, reapontar um ponteiro de storage, passá-lo adiante e copiá-lo para a memória
// (só o acesso a um membro pelo ponteiro exige view, type/pure-storage-pointer). A chamada a sum tem efeito
// (parâmetro em memory), por isso fica num comando próprio (R-EFFECTS).
pragma solidity ^0.8.0;

contract Memory {
    struct Inner {
        uint256 a;
    }

    struct Outer {
        uint256 a;
        Inner inner;
    }

    Outer internal stored;

    function sum(uint256[] memory xs) internal pure returns (uint256 s) {
        uint256 i = 0;
        while (i < xs.length) {
            s += xs[i];
            i += 1;
        }
    }

    function copied(Outer storage p) internal pure returns (uint256) {
        Outer memory m = p;
        m.inner.a += 1;
        return m.a + m.inner.a;
    }

    function aliased(Outer storage p) internal pure returns (uint256) {
        Outer storage q = p;
        return copied(q);
    }

    function built(uint256 n) public pure returns (uint256) {
        uint256[] memory xs = new uint256[](n);
        xs[0] = 1;
        Outer memory o = Outer(2, Inner(3));
        uint256 s = sum(xs);
        return s + o.inner.a;
    }

    function fromStorage() public view returns (uint256) {
        return aliased(stored);
    }
}
