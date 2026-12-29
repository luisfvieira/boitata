<p align="center">
  <img src="docs/logo.jpg" alt="Logo do Boitatá: uma cobra de fogo em volta do losango do Ethereum" width="240">
</p>

# Boitatá

[English](README.md) · **Português**

<p align="center">
  <img src="logo.jpg" alt="Logo do Boitatá" width="300">
</p>

Testes baseados em propriedades (estilo QuickCheck) para contratos Solidity, com semântica
formal em Rocq e interpretador extraído para Haskell.

O Boitatá é a cobra de fogo do folclore brasileiro que protege os campos. O comando é `boitata`,
sem acento.

Você escreve em Solidity o que deve valer, em funções `invariant_*` e `property_*`. O Boitatá
gera sequências de transações com vários atores, envios de ether, avanços do relógio e um
contrato atacante que procura reentrâncias. Ele executa as sequências num interpretador
provado correto em relação à semântica formal e confere as propriedades depois de cada passo.
Uma falha vira um contraexemplo mínimo, que pode ser exportado como teste Foundry.

```solidity
contract SavingsTest {
    ISavings public immutable savings;

    constructor(ISavings s) {
        savings = s;
    }

    /// O cofre guarda pelo menos o que deve aos atores.
    function invariant_solvent() public view returns (bool) { ... }

    /// Sacar mais nunca custa uma taxa menor.
    function property_feeMonotonic(uint256 a, uint256 b) public view returns (bool) { ... }
}
```

```text
$ boitata test Savings.sol
  OK      SavingsTest[ISavings=Savings]  (2000 sequências, 23378 passos, 32% sem sucesso)
  FALHOU  SavingsTest[ISavings=SavingsReentrant]
          invariante quebrado: SavingsTest.invariant_solvent()
          contraexemplo com 5 passos (...):
            1. ator1 → BoitataAttacker(boitataAttacker).arm_withdraw()  ⇒ ok
            ...
```

Os contratos são escritos em **MiniSol**, o subconjunto de Solidity 0.8.x com semântica formal.
Ele tem tipos valor, `string`, tuplas, `mapping`, arrays, structs, enums, declarações de nível de
arquivo, modificadores, eventos, erros customizados, ether, chamadas externas, `try`/`catch` e
`keccak256`. Herança, `import`, bibliotecas e `new` ficam de fora.

## Documentação

- [**Tutorial**](docs/tutorial/): propriedades em Solidity com a linha de comando e, na segunda
  parte, a EDSL tipada e a API Haskell.
- [**Relatório de resultados**](docs/RELATORIO.md): o que foi construído, o que está provado, a
  fidelidade ao `solc`, o desempenho e a comparação com Echidna, Medusa e Foundry.
- [**Especificação do MiniSol**](docs/semantica/minisol.tex): gramática, tipos, restrições e
  semântica operacional (`make -C docs/semantica` gera o PDF).
- [**Plano**](docs/PLANO.md) e [**decisões**](docs/decisoes/) (ADRs).
- [**Changelog**](CHANGELOG.md): o que foi implementado em cada versão.

## Status

As fases F0 a F13 do [plano](docs/PLANO.md) estão concluídas: todo o MiniSol da especificação está
no núcleo Rocq.
- **Formalização.** A sintaxe, a tipagem, o type checker, a elaboração, a semântica relacional e o
  interpretador estão em Rocq, com os teoremas obrigatórios provados sem axiomas: correção e
  completude do interpretador, determinismo, segurança de tipos, correção do type checker e da
  elaboração, e atomicidade do revert.
- **Fidelidade.** É conferida contra o `solc` 0.8.39 e o EVM, nos geradores legado e via-IR, pelo
  corpus, pelos testes de execução e pelo teste diferencial contínuo no CI.
- **Desempenho.** O interpretador extraído roda cerca de 159 mil transações por segundo.
- **Estudos de caso.** Nos estudos de caso (BlackJack com *commit-reveal*, ERC-20, um banco e um
  cofre ERC-4626), o Boitatá acha os 14 defeitos plantados.
- **Comparação.** Com cerca de 116 mil chamadas por campanha e 10 sementes, o Boitatá da `main`
  achou o defeito nas 140 campanhas das variantes, o Medusa em 138, o Foundry em 131 e o
  Echidna em 111; em 332 mutantes, o Medusa matou 104, o Boitatá 102, o Foundry 101 e o
  Echidna 85 ([resultados](experiments/RESULTADOS.md)).

A GitHub Action ([`action.yml`](action.yml)) baixa o binário da release com a versão da ação. A
release mais recente é a `v0.3.0`, com todo o MiniSol. O binário da release é para Linux x86_64;
nas outras plataformas, o Boitatá é compilado a partir do código-fonte.

## Toolchain

Versões fixadas em [ADR 0001](docs/decisoes/0001-toolchain.md): Rocq 9.1 + QuickChick 2.2.0,
GHC 9.10.3, cabal 3.16.1.0, Foundry (stable) com solc 0.8.39.

Para instalar tudo no `$HOME`, sem sudo (cerca de 6 GB):

```sh
scripts/setup-toolchain.sh           # ou: haskell | rocq | solidity | experiments
eval $(opam env --switch=solpbt)
```

## Build e uso

```sh
make -C coq                          # provas + extração para hs/solpbt-core/extracted/
cabal build boitata
alias boitata="$(cabal list-bin boitata)"
boitata test examples tests/pbt       # roda as campanhas; --help mostra as opções
(cd case-studies && boitata test)     # estudos de caso, com o boitata.toml do diretório
```

O código extraído é gerado, não versionado e nunca editado à mão
([ADR 0002](docs/decisoes/0002-extracao.md)).

## Testes

```sh
make -C coq qc                       # testes QuickChick
cabal test all                       # testes Haskell (depois do make)
cabal bench solpbt-core-bench        # benchmark do checkpoint do M1 (ADR 0003)
(cd ci/smoke && forge test)          # fumaça da toolchain Solidity
scripts/check-corpus.py              # corpus do MiniSol, exemplos e tutorial contra o solc 0.8.39
tests/semantica/run-both.sh          # fatos de execução da semântica (legado e via-IR)
scripts/check-edsl-ill-typed.py      # programas mal tipados da EDSL não compilam
scripts/check-pretty.py              # Solidity impresso no solc e no EVM
scripts/check-pbt-export.py          # contraexemplos exportados do motor PBT no EVM
scripts/check-difftest.py            # teste diferencial: interpretador × solc + EVM
experiments/run.py prepare           # experimentos da F11c (ver experiments/README.md)
make -C docs/semantica               # especificação em PDF
```

## Estrutura

| Diretório | Conteúdo |
|-----------|----------|
| `coq/` | Fonte da verdade: sintaxe, tipagem, semântica, interpretador, elaboração, Keccak-256, teoremas (tabela na seção 3 do PLANO), extração (`Extract.v`, `ExtrSolPbt.v`), QuickChick (`qc/`) |
| `hs/solpbt-core/` | Código extraído + API de execução (`SolPbt.Core.World`) + benchmark |
| `hs/solpbt-edsl/` | EDSL tipada: contratos MiniSol em Haskell, conferidos na compilação |
| `hs/solpbt-syntax/` | Parser e pretty-printer do MiniSol |
| `hs/solpbt-pbt/` | Motor PBT: geradores, execução de sequências, atacante gerado, shrinking, relatórios, exportação para o Foundry |
| `hs/solpbt-cli/` | Executável `boitata`: linha de comando, `boitata.toml` e NatSpec |
| `hs/solpbt-difftest/` | Teste diferencial (só CI): casos aleatórios exportados como testes Foundry |
| `hs/solpbt-experiments/` | Mutador e harness das outras ferramentas (`solpbt-exp`, F11c) |
| `hs/solpbt-tutorial/` | Código Haskell do tutorial e os testes que conferem o tutorial |
| `examples/` | Contratos de exemplo em MiniSol, com contratos de teste |
| `case-studies/` | Estudos de caso (BlackJack, ERC-20, Bank, ERC-4626): versão correta, variantes com defeitos e contrato de teste |
| `experiments/` | Mutantes e comparação com Echidna, Medusa e Foundry: driver, resultados (CSV) e relatório |
| `tests/minisol/` | Corpus do MiniSol: casos aceitos e rejeitados, com o identificador da regra |
| `tests/semantica/` | Fatos de execução da semântica, confirmados no EVM (Foundry) |
| `tests/pbt/`, `tests/cli/` | Casos do motor e da CLI, e os contraexemplos exportados |
| `ci/smoke/` | Projeto Foundry de fumaça (solc + forge) |
| `docs/` | Tutorial, relatório, especificação do MiniSol em LaTeX, plano e decisões (ADRs) |

## Licença

O Boitatá é distribuído sob a [Licença Apache 2.0](LICENSE) (ver também [`NOTICE`](NOTICE)). Os
contratos Solidity de exemplo (`examples/`, `case-studies/` e o tutorial) trazem
`SPDX-License-Identifier: MIT`, para serem copiados em outros projetos sem as condições da
Apache 2.0.
