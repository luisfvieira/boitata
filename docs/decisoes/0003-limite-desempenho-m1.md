# ADR 0003 — Limite de desempenho do checkpoint do M1

- **Status:** proposta (F0, 2026-11-21). Pode ser ajustada pelo autor até o fim do M1.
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
(F8). O limite continua "proposta" até o autor confirmá-lo.
