# ADR 0008 — Motor PBT mínimo (F8 no marco M1)

- **Status:** aceita (F8 mínima, 2026-11-22)
- **Refina:** fase F8 e marco M1 do PLANO; ADR 0007 (API de execução)
- **Completada por:** ADR 0023 (F8 completa)

## Contexto

O marco M1 termina com um "PBT simples sobre o MyToken" (F8 em versão mínima), seguido do
checkpoint de desempenho. A F8 completa pede geradores com viés de borda, sequências com
vários atores e contratos atacantes, ambiente variável, shrinking de sequências, `invariant_*`
em Solidity e na API Haskell, e exportação do contraexemplo como teste Foundry. O critério de
pronto é encontrar bugs plantados em MyToken/Bank com contraexemplo mínimo. Contratos
atacantes e o Bank dependem de chamadas externas, que só entram na F3b.

## Decisão

1. **Pacote `hs/solpbt-pbt`**, que executa contratos só pela API `SolPbt.Core.World` (ADR 0007).
   Para isso, `World` passa a reexportar os tipos de dados que os clientes precisam (`Ty`,
   `Value`, `Mutability`, `Contract`, `Program`) e ganha duas leituras de estado:
   `mappingEntries` (as chaves já escritas de um mapeamento) e `stateVariables`. Nenhuma das
   duas altera o estado, então as hipóteses dos teoremas continuam valendo.

2. **Geração com o `Gen` do QuickCheck; laço, shrinking e relatório próprios.** O `Gen` dá
   reprodutibilidade por semente (`mkQCGen`) e os combinadores de frequência. O driver e o
   `shrink` do QuickCheck não servem a sequências com estado: cada candidato precisa ser
   reexecutado no interpretador, e o shrinking só deve aceitar candidatos que falham *do mesmo
   jeito*.

3. **Campanha.** Uma campanha tem um mundo inicial já preparado (contratos implantados), os
   contratos alvo, os atores (remetentes) e invariantes Haskell sobre o `World`.
   - Cada sequência parte do mundo inicial e chama as funções `public`/`external` dos alvos,
     inclusive `view` e `pure`. Getters ficam de fora, porque não mudam o estado nem podem dar
     `Panic`.
   - A geração é intercalada com a execução, e a sequência para na primeira falha.
   - Uma falha é um invariante falso depois de uma chamada com sucesso ou um `Panic` com código
     em `cfgFailOnPanic`. Chamadas revertidas não mudam o mundo (T5), então os invariantes não
     são reconferidos depois delas. O padrão de `cfgFailOnPanic` é só `0x01` (`assert`), como
     no modo de asserções do Echidna e do Foundry. `0x11` e `0x12` são o comportamento normal
     da aritmética checked.

4. **Geradores dirigidos pela assinatura.**
   - `uintN`: bordas (0, 1, 2, 2^(N−1)−1, 2^(N−1), max−1, max), valores pequenos, valores
     uniformes no intervalo todo e vizinhos (±1) de um dicionário. O dicionário reúne os
     inteiros do estado inicial dos alvos e os já usados na sequência.
   - `address`: na maioria das vezes um ator, às vezes um alvo, `address(0)` ou um endereço
     qualquer.
   - O tamanho máximo das sequências cresce de 1 até `cfgMaxLength` na primeira metade da
     campanha, como o `size` do QuickCheck, para que falhas rasas apareçam em sequências curtas.

5. **Shrinking guloso.**
   - Os candidatos vêm nesta ordem: remover blocos de chamadas (do maior para o menor), trocar
     o remetente por um ator anterior na lista e reduzir argumentos. Inteiros vão em direção a
     zero (`shrinkIntegral`), endereços em direção aos primeiros atores e `true` vira `false`.
   - Cada candidato é estritamente menor numa ordem bem fundada, então o processo termina.
     Também há um orçamento de execuções.
   - O resultado é um mínimo local, que pode não ser o menor contraexemplo. Na primeira
     versão, `transferFrom(bob, bob, 1)` precedido de `mint` e `approve` ficava preso em 3
     chamadas. Por isso, depois da primeira falha, o motor junta até `cfgCandidates` (8)
     sequências que falham do mesmo jeito, reduz todas e escolhe a menor por (número de
     chamadas, custo dos argumentos e remetentes).

6. **Bugs plantados como exemplos.** `examples/MyTokenM1SelfTransfer.sol` lê os dois saldos
   antes de escrever, então uma transferência para si mesmo cria tokens.
   `examples/MyTokenM1Unchecked.sol` subtrai dentro de `unchecked` sem conferir o saldo. Os dois
   estão em `SolPbt.Core.Examples` e são conferidos pelo `check-corpus`. Os contraexemplos que
   o motor encontra são reexecutados no EVM em `tests/semantica/test/ExamplesM1.t.sol`
   (`test_m1Bug*`), com os dois geradores.

## Fora desta versão (F8 completa, depois do checkpoint)

- Contratos atacantes e o Bank (dependem das chamadas externas da F3b).
- Ambiente variável entre transações (`warp`/`roll` como passos da sequência).
- Implantações dentro da sequência e campanhas com vários contratos interagindo.
- `invariant_*` em Solidity e exportação do contraexemplo como teste Foundry.
- Geração mais informada. No MyTokenM1 correto, cerca de 64% das chamadas geradas revertem.

## Consequências

- Os testes em `hs/solpbt-pbt/test` encontram os dois bugs plantados e um `assert` alcançável
  só depois de 3 chamadas. Eles conferem que o contraexemplo é o mínimo em 10 sementes, e uma
  rodada avulsa com 200 sementes deu sempre o mínimo:
  - `alice → transfer(alice, 1)`;
  - uma transferência de saldo + 1;
  - `step(); step(); step()`.
- Uma campanha de 500 sequências no MyTokenM1 roda em cerca de 40 ms.
- Com isso, o M1 fica completo e falta só o checkpoint formal de desempenho (ADR 0003).
- `cabal run solpbt` mostra as três campanhas.
