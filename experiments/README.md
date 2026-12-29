# Experimentos da F11c

Mutantes das versões corretas dos estudos de caso e comparação do Boitatá com Echidna, Medusa e
Foundry, com um orçamento de cerca de 116 mil chamadas para cada uma. O método está no
[ADR 0029](../docs/decisoes/0029-f11c-mutacao-comparacao.md), e os resultados, em
[`RESULTADOS.md`](RESULTADOS.md).

## Como reproduzir

```sh
scripts/setup-toolchain.sh experiments       # Echidna, Medusa, crytic-compile e Slither (~200 MB)
export SOLPBT_EXP_RESULTS=experiments/rerun  # um diretório novo para os resultados
experiments/run.py prepare                   # experiments/work: campanhas e mutantes (solpbt-exp)
experiments/run.py variants --jobs 4         # 18 campanhas × 10 sementes × 4 ferramentas
experiments/run.py mutants --jobs 4          # 332 mutantes × 4 ferramentas, semente 1
experiments/run.py report                    # escreve experiments/rerun/RESULTADOS.md
```

Cada execução vira uma linha em `variants.csv` ou `mutants.csv`, no diretório de
`SOLPBT_EXP_RESULTS` (sem ela, em `results/`). Uma linha já gravada não roda de novo, então a
execução pode ser interrompida e retomada. Os CSVs de `results/` já têm todas as execuções: sem
um diretório novo, `variants` e `mutants` não rodam nada, e `report` só reescreve o
`RESULTADOS.md` gravado. Para publicar uma rodada nova, copie os CSVs dela para `results/` e
rode `report` sem a variável (`unset SOLPBT_EXP_RESULTS`). Para refazer uma parte, apague as linhas dela, ou use
`--only REGEX`, `--tools boitata,echidna` e `--seeds 1-3`. O Medusa não aceita semente, então as
execuções dele não se repetem exatamente.

## O que cada diretório de `work/` tem

- `Program.sol` e `boitata.toml`: o programa da campanha impresso pelo pretty-printer (as
  interfaces e os contratos implantados) e os argumentos de construtor configurados.
- `tools/`: o harness (`Harness.sol`, que importa `Tools.sol`, o programa com o atacante gerado),
  `echidna.yaml`, `medusa.json` e o projeto Foundry (`foundry.toml` e `test/Solpbt.t.sol`).
- `meta.json`: a campanha e, num mutante, o operador, o lugar e as linhas trocadas.

Para rodar uma ferramenta à mão, a partir do diretório `tools/` de uma campanha:

```sh
echidna Harness.sol --contract SolpbtHarness --config echidna.yaml
medusa fuzz --config medusa.json
forge test --match-contract SolpbtInvariants
(cd .. && boitata test Program.sol --runs 10000)
```
