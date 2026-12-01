# solpbt

Testes baseados em propriedades (estilo QuickCheck) para contratos Solidity, com semântica
formal em Rocq e interpretador extraído para Haskell. O plano completo está em
[`docs/PLANO.md`](docs/PLANO.md).

**Status:** marco M1 concluído, inclusive o checkpoint de desempenho, que manteve a arquitetura A.
Estão feitas as Fases 1 a 9
([ADR 0006](docs/decisoes/0006-formalizacao-coq-m1.md),
[ADR 0007](docs/decisoes/0007-api-execucao.md),
[ADR 0008](docs/decisoes/0008-motor-pbt-minimo.md),
[ADR 0020](docs/decisoes/0020-f5-edsl-tipada.md),
[ADR 0021](docs/decisoes/0021-f6-pretty-printer.md),
[ADR 0022](docs/decisoes/0022-f7-parser.md),
[ADR 0023](docs/decisoes/0023-f8-motor-pbt.md),
[ADR 0024](docs/decisoes/0024-f9-teste-diferencial.md)).
- A especificação do MiniSol (gramática, tipos, regras de tipagem e semântica operacional) está
  em [`docs/semantica/minisol.tex`](docs/semantica/minisol.tex).
- Em [`coq/`](coq/) estão a sintaxe, a tipagem, o type checker, a semântica relacional, o
  interpretador com fuel, a elaboração da forma concreta para a anotada e os teoremas
  obrigatórios, provados sem axiomas. Eles cobrem o fragmento M1 (`bool`, `uintN`, `address`,
  `mapping`, funções, `require` e transações) e os incrementos da F3b: `intN`, `bytesM`, todos os
  operadores sobre tipos valor, conversões e o condicional
  ([ADR 0009](docs/decisoes/0009-f3b-tipos-valor.md)), e a elaboração, que calcula os tipos dos
  literais e o tipo comum e insere as conversões implícitas
  ([ADR 0010](docs/decisoes/0010-elaboracao-rocq.md)), arrays, structs e enums em storage
  ([ADR 0011](docs/decisoes/0011-f3b-referencias-storage.md)), a memória
  ([ADR 0012](docs/decisoes/0012-f3b-memoria.md)), structs e arrays como argumentos e
  retornos de transações ([ADR 0013](docs/decisoes/0013-f3b-abi-valores-profundos.md)) e
  eventos e erros customizados ([ADR 0014](docs/decisoes/0014-f3b-eventos-erros.md)),
  constantes e imutáveis ([ADR 0015](docs/decisoes/0015-f3b-constantes-imutaveis.md)),
  modificadores ([ADR 0016](docs/decisoes/0016-f3b-modificadores.md)), ether e `payable`
  ([ADR 0017](docs/decisoes/0017-f3b-ether-payable.md)), chamadas externas de alto nível,
  com reentrância ([ADR 0018](docs/decisoes/0018-f3b-chamadas-externas.md)), e `receive`,
  `fallback`, chamada de baixo nível e `try`/`catch`
  ([ADR 0019](docs/decisoes/0019-f3b-baixo-nivel-try.md)), e `keccak256` sobre a
  codificação ABI de tipos valor, com o Keccak-256 em Rocq
  ([ADR 0026](docs/decisoes/0026-f11a-keccak256.md)). A atribuição composta avalia o lado
  direito antes do lugar, como o `solc` ([ADR 0027](docs/decisoes/0027-atribuicao-composta.md)).
- A API de execução Haskell (`SolPbt.Core.World`, em [`hs/solpbt-core`](hs/solpbt-core/)) roda
  o interpretador extraído. Os testes cobrem [`MyTokenM1`](examples/MyTokenM1.sol),
  [`AdoptionM1`](examples/AdoptionM1.sol), [`ValueTypes`](examples/ValueTypes.sol),
  [`Registry`](examples/Registry.sol), [`Ledger`](examples/Ledger.sol),
  [`Payroll`](examples/Payroll.sol), [`Catalog`](examples/Catalog.sol),
  [`FeeVault`](examples/FeeVault.sol), [`Timelock`](examples/Timelock.sol),
  [`Crowdfund`](examples/Crowdfund.sol), [`Vault`](examples/Vault.sol),
  [`Bank`](examples/Bank.sol) e [`CoinFlip`](examples/CoinFlip.sol), com os resultados
  confirmados no EVM.
- A EDSL tipada ([`hs/solpbt-edsl`](hs/solpbt-edsl/)) escreve contratos MiniSol em Haskell: um
  programa que compila passa na elaboração e no type checker extraídos, e os erros de tipo,
  permissão (`pure`/`view`/`payable`), efeitos e escopo aparecem na compilação Haskell. Os
  exemplos estão reescritos nela ([`SolPbt.EDSL.Examples`](hs/solpbt-edsl/src/SolPbt/EDSL/Examples/)),
  com o mesmo comportamento das versões escritas na forma concreta.
- O pretty-printer ([`hs/solpbt-syntax`](hs/solpbt-syntax/)) imprime os programas como
  Solidity 0.8.x. No CI, os exemplos impressos ([golden](hs/solpbt-syntax/test/golden/)) e
  contratos aleatórios da EDSL compilam com o `solc`, e os testes dos exemplos no EVM passam
  contra os exemplos impressos.
- O parser, no mesmo pacote, lê arquivos MiniSol e os entrega à elaboração extraída
  (`cabal run parse-check -- arquivo.sol`), com erros que citam a restrição ou o recurso fora do
  escopo. Ler um programa impresso devolve o mesmo programa, e o corpus `tests/minisol/` é a
  suíte de aceitação dele.
- O motor PBT ([`hs/solpbt-pbt`](hs/solpbt-pbt/)) gera sequências de transações com vários
  atores, envios de ether e mudanças do bloco (`warp`, `roll`, `prevrandao`). Ele confere
  invariantes Haskell, `assert` e as funções `invariant_*`/`property_*` dos contratos, e reduz a
  falha a um contraexemplo mínimo. Um atacante gerado da interface dos alvos procura
  reentrâncias. O contraexemplo vira um teste Foundry autocontido. O motor encontra os bugs
  plantados em [`MyTokenM1SelfTransfer`](examples/MyTokenM1SelfTransfer.sol) e
  [`MyTokenM1Unchecked`](examples/MyTokenM1Unchecked.sol) e a reentrância no banco vulnerável
  de [`tests/pbt/BankSolvency.sol`](tests/pbt/BankSolvency.sol), só com o atacante gerado.
  Os contraexemplos exportados ([`tests/pbt/export`](tests/pbt/export/)) são executados no EVM
  no CI.
- O teste diferencial ([`hs/solpbt-difftest`](hs/solpbt-difftest/)) confere o interpretador contra
  o solc e o EVM. Contratos aleatórios da EDSL e os exemplos, com sequências aleatórias de passos
  executadas no interpretador, viram testes Foundry que comparam no EVM cada resultado, os logs, os
  saldos e os getters, nos dois geradores. A cada execução, o CI testa casos novos. O teste
  encontrou uma divergência na avaliação de constantes na compilação, corrigida no Rocq.
- Os estudos de caso ([`case-studies/`](case-studies/), [ADR 0028](docs/decisoes/0028-f11b-estudos-de-caso.md))
  são um BlackJack escrito do zero, com sorteio por *commit-reveal*, um ERC-20 e um banco. Cada um
  tem a versão correta, variantes com defeitos conhecidos (aleatoriedade do bloco, reentrância,
  overflow em `unchecked`, controle de acesso) e um contrato de teste. `solpbt test`, no
  diretório, passa nas versões corretas e acha as 11 variantes, e os contraexemplos exportados
  falham no EVM. Os exemplos também têm contratos de teste com os seus invariantes.
- Os experimentos da F11c ([`experiments/`](experiments/), [ADR 0029](docs/decisoes/0029-f11c-mutacao-comparacao.md))
  comparam o solpbt com Echidna, Medusa e Foundry nos estudos de caso, com o mesmo número de
  chamadas: um harness gerado faz as outras ferramentas rodarem a mesma campanha, e mutantes das
  versões corretas medem o que cada ferramenta acha. Os resultados estão em
  [`experiments/RESULTADOS.md`](experiments/RESULTADOS.md).
- O benchmark do checkpoint do M1 mede cerca de 194 mil tx/s, contra o limite de 1 000. O CI falha
  abaixo de 5 000 tx/s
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
cabal run solpbt         # demo: API de execução e campanhas PBT
cabal bench              # benchmark do checkpoint do M1 (ADR 0003)
(cd ci/smoke && forge test)
scripts/check-corpus.py   # corpus do MiniSol e exemplos contra o solc 0.8.39
tests/semantica/run-both.sh  # fatos de execução da semântica (legado e via-IR)
scripts/check-pbt-export.py  # contraexemplos exportados do motor PBT no EVM
(cd case-studies && cabal run -v0 solpbt -- test)  # estudos de caso (F11b)
scripts/check-difftest.py    # teste diferencial: interpretador × solc + EVM
experiments/run.py prepare   # experimentos da F11c (ver experiments/README.md)
make -C docs/semantica    # especificação em PDF
```

O código extraído é gerado, não versionado e nunca editado à mão
([ADR 0002](docs/decisoes/0002-extracao.md)).

## Estrutura

| Diretório | Conteúdo |
|-----------|----------|
| `coq/` | Fonte da verdade: sintaxe, tipagem, semântica, interpretador, teoremas (tabela na seção 3 do PLANO), extração (`Extract.v`, `ExtrSolPbt.v`), QuickChick (`qc/`) |
| `hs/solpbt-core/` | Código extraído + API de execução (`SolPbt.Core.World`) + benchmark |
| `hs/solpbt-pbt/` | Motor PBT: geradores, execução de sequências, shrinking, relatórios, exportação para o Foundry |
| `hs/solpbt-difftest/` | Teste diferencial (só CI): casos aleatórios exportados como testes Foundry |
| `hs/solpbt-cli/` | Executável `solpbt` |
| `hs/solpbt-experiments/` | Mutador e harness das outras ferramentas (`solpbt-exp`, F11c) |
| `tests/minisol/` | Corpus do MiniSol: casos aceitos e rejeitados, com o identificador da regra |
| `tests/semantica/` | Fatos de execução da semântica, confirmados no EVM (Foundry) |
| `examples/` | Contratos de exemplo em MiniSol (Adoption, MyToken, Bank, as versões M1 e as variantes com bugs plantados), com contratos de teste |
| `case-studies/` | Estudos de caso (BlackJack, ERC-20, Bank): versão correta, variantes com defeitos e contrato de teste |
| `experiments/` | Mutantes e comparação com Echidna, Medusa e Foundry: driver, resultados (CSV) e relatório |
| `ci/smoke/` | Projeto Foundry de fumaça (solc + forge) |
| `docs/` | Plano, decisões (ADRs), especificação do MiniSol em LaTeX |
