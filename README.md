# solpbt

Testes baseados em propriedades (estilo QuickCheck) para contratos Solidity, com semântica
formal em Rocq e interpretador extraído para Haskell. O plano completo está em
[`docs/PLANO.md`](docs/PLANO.md).

**Status:** Fase 1 concluída. A especificação do MiniSol (gramática, tipos e regras de tipagem)
está em [`docs/semantica/minisol.tex`](docs/semantica/minisol.tex), com o corpus de casos
aceitos e rejeitados em [`tests/minisol/`](tests/minisol/) e exemplos em
[`examples/`](examples/). O código ainda é o "hello world" da Fase 0 (aritmética `uint256`
percorrendo a cadeia Rocq → extração → Haskell → CI).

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
(cd ci/smoke && forge test)
scripts/check-corpus.py   # corpus do MiniSol e exemplos contra o solc 0.8.39
make -C docs/semantica    # especificação em PDF
```

O código extraído é gerado, não versionado e nunca editado à mão
([ADR 0002](docs/decisoes/0002-extracao.md)).

## Estrutura

| Diretório | Conteúdo |
|-----------|----------|
| `coq/` | Fonte da verdade: definições, provas, extração (`Extract.v`, `ExtrSolPbt.v`) |
| `hs/solpbt-core/` | Código extraído + wrappers Haskell |
| `hs/solpbt-cli/` | Executável `solpbt` |
| `tests/minisol/` | Corpus do MiniSol: casos aceitos e rejeitados, com o identificador da regra |
| `examples/` | Contratos de exemplo em MiniSol (Adoption, MyToken, Bank) |
| `ci/smoke/` | Projeto Foundry de fumaça (solc + forge) |
| `docs/` | Plano, decisões (ADRs), especificação do MiniSol em LaTeX |
