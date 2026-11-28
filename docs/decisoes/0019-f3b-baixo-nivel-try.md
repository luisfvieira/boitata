# ADR 0019 — F3b, incremento 8b: receive, fallback, chamada de baixo nível e try

- **Status:** aceita (F3b, incremento 8b, 2026-11-26)
- **Refina:** ADR 0018 (chamadas externas de alto nível), ADR 0006 (ordem dos incrementos)

## Contexto

O ADR 0018 dividiu o último incremento do ADR 0006. O 8b completa a F3b com o que falta da
seção "Chamadas externas" da Parte II: as entradas alternativas `receive` e `fallback` (regras
M5 e M6 da chamada de mensagem), a chamada de baixo nível (S-Low) e `try`/`catch` (S-Try). Os
fatos de execução já estavam confirmados em `tests/semantica/test/Calls.t.sol`
(`test_fallbackDispatch`, `test_lowLevel`, `test_tryCatch`, `test_value`, `test_staticCall`,
`test_returnDecoding`, `test_noCode`, `test_constructorCalls`, `test_eventsRolledBack`). No solc
0.8.39 foram conferidos: `receive` é `external payable` e sem parâmetros, único; `fallback` é
`payable` ou não, nunca `view`; `msg.value` num `fallback` que não é `payable` é erro; a chamada
de baixo nível é `mut` e só existe em `address`; o resultado é `bool`; `try` exige ao menos uma
cláusula; `returns` tem o número de retornos da função; `catch Panic` liga um `uint256`; e o
solc só avisa quando um nome de `returns` repete uma local (R-SHADOW).

O exemplo é o `examples/Bank.sol` da F2: o banco correto, o vulnerável e o atacante que reentra
a partir de `receive`, já confirmado no EVM em `Examples.t.sol`.

## Decisão

1. **Entradas alternativas.** O contrato anotado ganha `c_receive` e `c_fallback`, declarações
   de função sem parâmetros nem retornos (F-Recv, F-Fb em `alt_ok`). A chamada de mensagem ganha
   `m_empty` (dados vazios). `entry_of` é a entrada da chamada (nenhuma com dados vazios), e
   `alt_entry` escolhe `receive` e depois `fallback` para dados vazios, e `fallback` para uma
   assinatura desconhecida. As regras `M_Alt`, `M_AltRev` e `M_AltNotPayable` executam o corpo
   num quadro novo, como M3, e o resultado não tem retornos; sem entrada alternativa, a
   chamada falha sem dados (`M_NoEntry`).

2. **Transações.** Uma transação com um nome sem entrada passa pela chamada de mensagem, que
   executa o `fallback`. Uma transação nova, `TxSend`, tem dados vazios e passa pela chamada de
   mensagem com `m_empty`; para uma conta sem código, só transfere. As demais transações não
   mudam.

3. **Chamada de baixo nível.** `SLow k ea ev` avalia o destino e o valor (sem a opção, o literal
   0); valor em modo estático reverte no quadro corrente; a chamada de mensagem herda o modo
   estático, e o resultado vira `true` ou `false` em `k`: descartado, uma local `bool` nova
   (`(bool ok, ) = ...`) ou uma local `bool` existente (`(ok, ) = ...`). Ela nunca reverte o
   chamador.

4. **`try`/`catch`.** O resultado de `ext_call` passa a ter três casos: os retornos, um revert
   do próprio chamador (avaliação, destino sem código, valor em modo estático, retorno
   incompatível) e a falha do chamado. Só o último é capturado. `STry` liga os nomes de
   `returns` (todos ou nenhum, com os tipos dos retornos) no bloco de sucesso; numa falha,
   `catch_sel` escolhe `Error`, `Panic` (com o código ligado) ou a cláusula geral, e sem
   cláusula o `try` relança os dados. As cláusulas ficam no comando como opções, e a tipagem
   tipa o corpo de cada uma (vazio se ausente).

5. **Limites.** `catch Error(string memory x)` com o nome ligado espera as strings (R-STRING);
   sem o nome, a cláusula é aceita. O resultado de uma chamada de baixo nível só vai para uma
   local, não para uma variável de estado. O código ligado por `catch Panic` é tomado módulo
   2^256: os códigos são constantes menores que 256, e assim T3 não precisa de um invariante
   sobre os dados de revert.

6. **Provas.** T1, T2, T5 e a localidade só ganharam casos. Em T3, o caso das entradas
   alternativas usa `safe_s` para o corpo (a tipagem vem de `alt_ok`), o caso de `try` usa
   `bind_opt_ok` e `catch_sel_ok` para o ambiente de cada bloco, e a chamada de baixo nível,
   `low_bind_ok`. As transações que passam pela chamada de mensagem usam `safe_m`. Os dez
   teoremas continuam fechados no contexto global.

7. **Elaboração e API.** `Surface.v` ganha `sc_receive`, `sc_fallback`, `SsLow` e `SsTry`;
   `prep` expande os modificadores e as constantes de `receive` e `fallback`; a elaboração
   confere que os tipos de `returns` são idênticos aos retornos (`try_rets_ok`). Interfaces
   não declaram `receive` nem `fallback` (R-INTERFACE-RECEIVE). `SolPbt.Core.Build` ganha
   `withReceive`, `withFallback`, `lowCall` e `tryCall`; `SolPbt.Core.World`, `send` e
   `SendTx`.

## Consequências

- `examples/Bank.sol` roda no interpretador extraído com os resultados de `Examples.t.sol`
  (o banco vulnerável perde 6 ether em 5 reentradas; no correto, o ataque reverte com
  `TransferFailed()`). O motor PBT quebra "ether do banco >= soma dos saldos" no banco
  vulnerável e reduz o contraexemplo a um depósito de 1 wei e um `attack{value: 1}`,
  confirmado no EVM (`ExamplesF3bBankTest`).
- Os fatos de `Calls.t.sol` sobre `try`, baixo nível, `receive`, `fallback`, construção e
  eventos revertidos também rodam no interpretador extraído, com os mesmos resultados.
- O gerador do QuickChick ganha `receive` e `fallback` em metade dos contratos, a chamada de
  baixo nível a si mesmo e `try this.h(...)` com o retorno ligado e as cláusulas `Panic(x)` e
  geral.
- Com o 8b, a F3b está completa: todo o MiniSol da Parte II está formalizado, com as exceções
  registradas (strings, declarações de nível de arquivo e nomes qualificados, tuplas, o
  comprimento de array fixo dado por uma constante).
- Verificações: Haskell 223 testes no núcleo e 37 no motor PBT; EVM 178 testes por gerador;
  corpus 238 casos e 16 exemplos; QuickChick 3 × 10 mil; benchmark ~160 mil tx/s; os dez
  teoremas, `msg_revert_atomic` e `locality` fechados no contexto global; PDF da especificação
  com 48 páginas.
