// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";
import {Loops} from "./LoopsSource.sol";
import {LoopsWhile} from "./LoopsWhile.sol";

/// A reescrita de `for` e `do`-`while` em `while` feita pelo parser da F7 (ADR 0022): um
/// `continue` vira o `break` de um laço interno de uma volta (e assim o pós-comando do `for` e a
/// condição do `do`-`while` executam), e um `break` junto com `continue` passa por uma variável
/// nova. `LoopsWhile` é a leitura de `Loops` impressa pelo pretty-printer; as duas executam igual
/// (valores de retorno e dados de revert), com os mesmos valores que o interpretador extraído
/// (hs/solpbt-syntax/test/Loops.hs).
contract LoopsTest is Base {
    Loops internal src;
    LoopsWhile internal rw;

    function setUp() public {
        src = new Loops();
        rw = new LoopsWhile();
    }

    /// As duas versões devolvem os mesmos bytes (ou o mesmo revert); devolve o resultado.
    function both(bytes memory data) internal returns (bytes memory) {
        (bool ok1, bytes memory r1) = address(src).call(data);
        (bool ok2, bytes memory r2) = address(rw).call(data);
        require(ok1 == ok2 && same(r1, r2), "the rewritten loop differs");
        require(ok1, "unexpected revert");
        return r1;
    }

    function check(bytes4 sel, uint256[13] memory want, bool withLimit) internal {
        for (uint256 n = 0; n <= 12; n++) {
            bytes memory data = withLimit
                ? abi.encodeWithSelector(sel, n, uint256(30))
                : abi.encodeWithSelector(sel, n);
            require(same(both(data), abi.encode(want[n])), "unexpected value");
        }
    }

    /// `for` com `continue` (o pós-comando executa), com `continue` e `break`, aninhado, e
    /// `return` dentro do laço; `for (;;)`.
    function test_loopRewriteFor() public {
        check(Loops.sumSkip.selector, [uint256(0), 1, 3, 3, 7, 12, 12, 19, 27, 27, 37, 48, 48], false);
        check(Loops.evenSquares.selector, [uint256(0), 0, 0, 2, 2, 6, 6, 6, 6, 6, 6, 6, 6], true);
        check(Loops.nested.selector, [uint256(0), 0, 1, 5, 17, 41, 86, 158, 158, 158, 158, 158, 158], false);
        check(Loops.returnInside.selector, [uint256(1), 1, 1, 1, 1, 1, 50, 50, 50, 50, 50, 50, 50], false);
        require(same(both(abi.encodeCall(Loops.noHeader, ())), abi.encode(uint256(5))), "noHeader");
    }

    /// `do`-`while`: `continue` vai para a condição; com `break` e `continue`.
    function test_loopRewriteDo() public {
        check(Loops.doOdd.selector, [uint256(1), 1, 1, 4, 4, 9, 9, 16, 16, 25, 25, 36, 36], false);
        check(Loops.doBreak.selector, [uint256(1), 1, 3, 3, 7, 12, 12, 12, 12, 12, 12, 12, 12], false);
    }

    /// O pós-comando executado depois de um `continue` tem aritmética checked: o laço termina com
    /// Panic(0x11) nas duas versões.
    function test_loopRewriteCheckedPost() public {
        uint8[5] memory starts = [0, 1, 200, 254, 255];
        for (uint256 k = 0; k < 5; k++) {
            bytes memory data = abi.encodeCall(Loops.checkedPost, (starts[k]));
            (bool ok1, bytes memory r1) = address(src).call(data);
            (bool ok2, bytes memory r2) = address(rw).call(data);
            require(!ok1 && !ok2 && same(r1, panicData(0x11)) && same(r2, panicData(0x11)), "expected Panic(0x11)");
        }
    }
}
