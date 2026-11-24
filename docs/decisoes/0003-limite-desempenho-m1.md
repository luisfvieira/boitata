# ADR 0003 — Limite de desempenho do checkpoint do M1

- **Status:** aceita (checkpoint do M1, 2026-11-24). Proposta na F0 (2026-11-21) e confirmada
  pelo autor no fim do M1. Resultado: arquitetura A.
- **Resolve:** questão em aberto "Limite de desempenho do checkpoint do M1" (PLANO §9)

## Contexto

No fim do M1, o interpretador extraído é medido no MyToken. Se ficar abaixo de um limite, o
projeto migra para a arquitetura B (interpretador Haskell escrito à mão, com o extraído como
oráculo). O limite precisa ser definido antes da medição, para que a decisão não seja tomada
depois de ver o resultado.

## Decisão

**Limite: 1 000 transações por segundo** em um único núcleo, medido da seguinte forma:

- **Carga:** uma sequência fixa (semente fixa) de 10 000 transações sobre o MyToken, com 5 atores
  e uma mistura de `transfer`, `approve` e `transferFrom`. Cerca de 10% das transações devem
  reverter (saldo ou allowance insuficiente).
- **O que conta:** apenas a execução no interpretador, incluindo a checagem de um invariante
  (soma dos saldos = supply) após cada transação. Ficam de fora a geração, o shrinking e o
  relatório.
- **Como medir:** benchmark `tasty-bench` compilado com `-O2`, mediana de pelo menos 5 execuções,
  na máquina de desenvolvimento (registrar CPU e versão do GHC no resultado).
- **Regra:** abaixo de 1 000 tx/s, migrar para a arquitetura B. Entre 1 000 e 5 000 tx/s, seguir
  com o extraído e registrar os gargalos para otimizar (realizadores, representação dos mapas).

## Justificativa

Uma execução padrão do motor PBT tem cerca de 100 sequências × 100 transações = 10⁴ transações.
A 1 000 tx/s isso leva cerca de 10 s, o limite do aceitável para rodar a cada mudança no
dia a dia (D1). Ferramentas comparáveis (Echidna, Medusa) executam milhares de transações por
segundo em EVM real. Abaixo de 10³ tx/s, a ferramenta deixaria de ser competitiva.

## Consequências

- O benchmark faz parte do entregável do M1 e fica em `hs/solpbt-core/bench/`.
- O resultado da medição é anexado a este ADR.

## Medição preliminar (F4, 2026-11-22)

Feita com o benchmark `hs/solpbt-core/bench` (`cabal bench solpbt-core-bench`), seguindo a
metodologia acima:
- carga: 10 000 transações, com 1 004 reverts (10%);
- o invariante foi verificado depois de cada transação;
- máquina: AMD Ryzen 5 5600X, GHC 9.10.3, `-O2`.

Resultado: mediana de 5 execuções de 47 ms, ou seja, **cerca de 213 000 tx/s**. O tasty-bench
mede 46,9 ms ± 4,4 ms. Isso fica bem acima do limite de 1 000 tx/s e da faixa de otimização
(até 5 000 tx/s).

A medição oficial do checkpoint é repetida no fim do M1, depois da versão mínima do motor PBT
(F8).

## Medição oficial do checkpoint (fim do M1, 2026-11-24)

Feita depois da F8 mínima, com o mesmo benchmark e a mesma metodologia:
- carga: 10 000 transações, com 1 004 reverts (10%), e o invariante válido em todas;
- máquina: AMD Ryzen 5 5600X, GHC 9.10.3, `-O2`.

Foram três rodadas do benchmark, cada uma com a mediana de 5 execuções:

| Rodada | Mediana | Vazão | tasty-bench (média) |
|--------|---------|-------|---------------------|
| 1 | 51,7 ms | 193 461 tx/s | 50,5 ms ± 3,5 ms |
| 2 | 51,0 ms | 195 971 tx/s | 51,8 ms ± 5,2 ms |
| 3 | 51,7 ms | 193 494 tx/s | 49,5 ms ± 2,7 ms |

Resultado: **cerca de 194 000 tx/s**, quase 200 vezes o limite e quase 40 vezes o topo da
faixa de otimização. A diferença para a medição preliminar (213 000 tx/s) está dentro da
variação entre sessões. O código do interpretador não mudou.

## Decisão do checkpoint

1. **O limite de 1 000 tx/s está confirmado e o projeto segue com a arquitetura A:** o motor PBT
   executa diretamente o interpretador extraído do Rocq. A arquitetura B (interpretador escrito
   à mão, com o extraído como oráculo) não é necessária.
2. **Vigilância de regressão.** O fragmento M1 é pequeno, e a F3b (heap, chamadas externas,
   eventos, ether, modificadores) vai encarecer cada transação. O benchmark passa a falhar,
   e com ele o CI, se a mediana ficar abaixo de **5 000 tx/s**, o início da faixa de
   otimização, ou se o invariante for violado. A medição é repetida no fim da F3b, quando a
   carga deve passar a usar o MyToken completo.
