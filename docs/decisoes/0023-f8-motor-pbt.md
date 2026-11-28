# ADR 0023 — F8: motor PBT completo

- **Status:** aceita (F8, 2026-11-28)
- **Refina:** D7 do plano, ADR 0007 (API de execução), ADR 0008 (motor mínimo)

## Contexto

A versão mínima da F8 (ADR 0008) gera sequências de chamadas com atores e argumentos com viés de
borda, confere invariantes Haskell e `assert` e reduz a falha a um contraexemplo mínimo. Os
incrementos da F3b acrescentaram ether, chamadas externas e `receive`, e o motor passou a
encontrar reentrâncias com atacantes escritos à mão como alvos. Faltavam o ambiente variável,
os envios de ether, as propriedades em Solidity (`invariant_*`/`property_*`, D7), um atacante
que o usuário não precise escrever e a exportação do contraexemplo como teste Foundry. O
critério de pronto é encontrar bugs plantados em MyToken e Bank com contraexemplo mínimo.

## Decisão

1. **Passos.** Uma sequência é feita de passos (`Step`): uma chamada; um envio de ether com
   dados vazios a um alvo que tem `receive` ou `fallback` (com valor só se ele aceita); e as
   mudanças do bloco, que avançam `block.timestamp` (`warp`) ou `block.number` (`roll`) ou
   trocam `block.prevrandao`. As mudanças do bloco não são transações: o estado global não
   muda, e os invariantes são conferidos de novo depois delas. Os avanços do relógio vêm de
   poucos segundos, das durações comuns (hora, dia, semana, 30 e 365 dias) e dos inteiros do
   estado inicial (prazos), com os vizinhos. O valor enviado passa a ir, às vezes, até o maior
   saldo de um ator. `cfgBlockSteps` desliga as mudanças do bloco.

2. **Roteiro.** O preparo de uma campanha é um roteiro (`SolPbt.PBT.Setup`): a mônada
   `SetupM` implanta contratos, define saldos iniciais, faz chamadas e envios e muda o bloco
   pela API `World`, e registra cada passo. `fromSetup` cria a campanha com o mundo preparado e
   o roteiro, que a exportação refaz; `setupFile` lê o programa de um arquivo `.sol` com o
   parser (F7). Os atores padrão são `0x10000`, `0x20000` e `0x30000`, como no Echidna, para
   que um contrato de teste em Solidity possa citá-los.

3. **Propriedades em Solidity.** Nas funções dos contratos alvo:
   - `invariant_*()`, `view` ou `pure`, sem parâmetros, devolvendo `bool`, é conferida depois de
     cada passo, com o primeiro ator como remetente. Devolver `false` ou reverter quebra o
     invariante.
   - `property_*(...)`, `view` ou `pure`, devolvendo `bool`, é chamada como um passo, com
     argumentos gerados. Devolver `false` é uma falha. Um revert é uma pré-condição não
     satisfeita e descarta o caso, exceto um `Panic` de `cfgFailOnPanic`.

   Essas funções não são chamadas como as demais; declaradas de outro jeito, tornam a campanha
   inválida. Elas ficam num contrato de teste, que é um alvo, ou no próprio contrato. Como o
   MiniSol não tem `import`, o contrato de teste fica no mesmo arquivo que os contratos que ele
   observa (`tests/pbt/*.sol`).

4. **Atacante gerado.** `attackerFor` escreve, a partir da interface dos alvos, um contrato que
   é um ator com código. `call_f(...)` chama `f` do alvo e repassa o valor recebido.
   `arm_f(...)` guarda os argumentos de uma reentrada. O `receive` e o `fallback` executam a
   reentrada uma vez, quando um alvo envia ether ao atacante ou o chama. Entram as funções que
   mudam o estado, com parâmetros de tipo valor e retornos sem structs nem enums, porque um
   contrato não usa os tipos nomeados de outro (ADR 0018).
   - O atacante é a forma concreta, conferida pela elaboração e pelo type checker extraídos
     quando o mundo é criado. Ele é uma exceção à regra de escrever programas Haskell na EDSL:
     é gerado de assinaturas conhecidas só em tempo de execução, que a EDSL, indexada por tipos
     Haskell, não representa sem uma testemunha por tipo.
   - Uma propriedade confere que o atacante de 200 programas aleatórios da EDSL é aceito.
   - Nos testes, o motor encontra a reentrância no `VulnerableBank` só com o atacante gerado.

5. **Exportação para o Foundry.** `exportFoundry` escreve um teste autocontido. Ele declara só
   os cheatcodes que usa, sem forge-std, e importa os arquivos do usuário ou imprime o programa
   com o pretty-printer (F6). O atacante gerado é sempre impresso.
   - **Preparo.** O `setUp` refaz o roteiro. Cada contrato é implantado no endereço que o
     interpretador usou, como no `deployCodeTo` do forge-std: o código de criação com os
     argumentos é posto no endereço, executado por uma chamada do remetente, e trocado pelo
     código que o construtor devolve. Assim, endereços nos argumentos e no estado coincidem.
     Num experimento, confirmamos no EVM, nos dois geradores, que imutáveis, `msg.sender`,
     `msg.value` (pago pelo remetente com `prank`) e `block.timestamp` saem iguais aos de uma
     criação comum.
   - **Passos.** `test_counterexample` refaz os passos com `prank`, `warp`, `roll` e
     `prevrandao`. Os argumentos escalares vão por `abi.encodeCall`, e arrays e structs pelo
     seletor e os dados codificados.
   - **Conferência final.** O teste termina conferindo a propriedade violada, então falha
     enquanto o bug existir. Os invariantes são conferidos por uma chamada a `solpbtCheck`, e um
     revert também os viola. Um invariante Haskell pode dar a sua forma Solidity no mundo final
     (`invariantWithSolidity`); sem ela, o teste só reproduz a sequência.
   - **Modo estrito.** Cada passo compara o sucesso e os dados de retorno ou de revert com os do
     interpretador (`SolPbt.PBT.Abi` codifica os valores; o seletor de um erro customizado é
     calculado no próprio Solidity). Uma transação inválida no interpretador é, no EVM, uma
     chamada que falha sem dados e sem mudar o estado; isso também foi confirmado num
     experimento.

6. **Dependências.** `solpbt-pbt` passa a depender de `solpbt-syntax`. Para não fechar um ciclo
   entre pacotes (`solpbt-syntax` testa com a EDSL), o teste diferencial EDSL × `Build` saiu de
   `hs/solpbt-edsl/test` para `hs/solpbt-pbt/test/EdslExamples.hs`. Ele usa o gerador de
   chamadas do motor.

7. **Fora desta versão.**
   - Implantações dentro das sequências.
   - Várias reentradas por passo e reentradas em funções com arrays, structs ou enums.
   - A convenção de implantação sem roteiro e o arquivo de configuração, que são da F10.
   - Gas (o interpretador tem fuel).

## Verificação

- `cabal test solpbt-pbt` (109 testes). O contraexemplo é o mínimo em 10 sementes nos casos
  abaixo:
  - a transferência para si mesmo, pelo `invariant_*` de um contrato de teste;
  - a média de 1 e 1, por uma `property_*`;
  - a reentrância no `VulnerableBank` pelo atacante gerado (um depósito, o depósito do atacante,
    `arm_withdraw` e `call_withdraw`);
  - o lance no instante do fim de um leilão (`warp +1000`, `settle`, `bid`);
  - um envio de 1001 wei ao `receive` de um cofrinho.

  Os testes do motor mínimo continuam passando com as mudanças do bloco ligadas.
- Os contraexemplos de 11 campanhas são exportados no modo estrito, e um também no modo comum,
  como golden em `tests/pbt/export` (`SOLPBT_ACCEPT=1` os reescreve). No CI,
  `scripts/check-pbt-export.py` confere, nos dois geradores, que cada teste falha na
  conferência final, com a mensagem `solpbt: ...`, depois de todos os passos terem o resultado
  do interpretador. Isso confirma no EVM os contraexemplos dos bugs plantados em MyToken
  (os dois) e Bank e os dos demais casos. Como controle, um dado esperado alterado faz o teste
  falhar com `SolpbtStepDiffers`.

## Consequências

- A F10 monta a CLI sobre `setupFile`, `fromSetup`, `check` e `exportFoundry`.
- Um contraexemplo encontrado pelo motor vira um teste de regressão do projeto do usuário.
- A base de confiança não muda: o motor e a exportação são Haskell sem prova, cobertos por
  testes e pela execução dos testes exportados no EVM.
