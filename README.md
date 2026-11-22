# solpbt

Testes baseados em propriedades (estilo QuickCheck) para contratos Solidity, com semântica
formal em Rocq e interpretador extraído para Haskell. O plano completo está em
[`docs/PLANO.md`](docs/PLANO.md).

**Status:** Fases 1 a 4 concluídas; as Fases 3 e 4 no fragmento do marco M1
([ADR 0006](docs/decisoes/0006-formalizacao-coq-m1.md),
[ADR 0007](docs/decisoes/0007-api-execucao.md)).
- A especificação do MiniSol (gramática, tipos, regras de tipagem e semântica operacional) está
  em [`docs/semantica/minisol.tex`](docs/semantica/minisol.tex).
- Em [`coq/`](coq/) estão a sintaxe, a tipagem, o type checker, a semântica relacional, o
  interpretador com fuel e os cinco teoremas obrigatórios, provados sem axiomas. Eles cobrem o
  fragmento M1: `bool`, `uintN`, `address`, `mapping`, funções, `require` e transações.
- A API de execução Haskell (`SolPbt.Core.World`, em [`hs/solpbt-core`](hs/solpbt-core/)) roda
  o interpretador extraído. Os testes cobrem [`MyTokenM1`](examples/MyTokenM1.sol) e
  [`AdoptionM1`](examples/AdoptionM1.sol), com os resultados confirmados no EVM.
- O benchmark do checkpoint do M1 mede cerca de 200 mil tx/s
  ([ADR 0003](docs/decisoes/0003-limite-desempenho-m1.md)).
- O corpus de casos aceitos e rejeitados está em [`tests/minisol/`](tests/minisol/).
- Os testes que confirmam no EVM os fatos de execução da semântica estão em
  [`tests/semantica/`](tests/semantica/).

## Toolchain

Versões fixadas em [ADR 0001](docs/decisoes/0001-toolchain.md): Rocq 9.1 + QuickChick 2.2.0,
GHC 9.10.3, cabal 3.16.1.0, Foundry (stable) com solc 0.8.39.

Para instalar tudo no `$HOME`, sem sudo (cerca de 6 GB):

```sh
scripts/setup-toolchain.sh           # ou: haskell | rocq | solidity
eval $(opam env --switch=solpbt)
```

## Build e testes

```sh
make -C coq              # provas + extração para hs/solpbt-core/extracted/
make -C coq qc           # testes QuickChick
cabal test all           # testes Haskell (depois do make)
cabal run solpbt         # demo
cabal bench              # benchmark do checkpoint do M1 (ADR 0003)
(cd ci/smoke && forge test)
scripts/check-corpus.py   # corpus do MiniSol e exemplos contra o solc 0.8.39
tests/semantica/run-both.sh  # fatos de execução da semântica (legado e via-IR)
make -C docs/semantica    # especificação em PDF
```

O código extraído é gerado, não versionado e nunca editado à mão
([ADR 0002](docs/decisoes/0002-extracao.md)).

## Estrutura

| Diretório | Conteúdo |
|-----------|----------|
| `coq/` | Fonte da verdade: sintaxe, tipagem, semântica, interpretador, teoremas (tabela na seção 3 do PLANO), extração (`Extract.v`, `ExtrSolPbt.v`), QuickChick (`qc/`) |
| `hs/solpbt-core/` | Código extraído + API de execução (`SolPbt.Core.World`) + benchmark |
| `hs/solpbt-cli/` | Executável `solpbt` |
| `tests/minisol/` | Corpus do MiniSol: casos aceitos e rejeitados, com o identificador da regra |
| `tests/semantica/` | Fatos de execução da semântica, confirmados no EVM (Foundry) |
| `examples/` | Contratos de exemplo em MiniSol (Adoption, MyToken, Bank e as versões M1) |
| `ci/smoke/` | Projeto Foundry de fumaça (solc + forge) |
| `docs/` | Plano, decisões (ADRs), especificação do MiniSol em LaTeX |
