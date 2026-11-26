# ADR 0014 — F3b, incremento 4: eventos e erros customizados

- **Status:** aceita (F3b, incremento 4, 2026-11-25)
- **Refina:** ADR 0013 (valores profundos), ADR 0006 (ordem dos incrementos), ADR 0007 (API de execução)

## Contexto

Pela ordem do ADR 0006, depois de arrays, structs e memória vêm os eventos e os erros
customizados. A especificação já define `S-Emit`, o log `L` no estado global e os dados de
revert `Custom(sig, d⃗)`, com os argumentos como valores profundos (seção "Valores"). O
incremento 3c deixou prontos `prof` e o orçamento `dfits`, que servem também aqui.

## Decisão

1. **Declarações.** `contract` ganha `c_events` (nome e parâmetros, cada um com tipo e a marca
   `indexed`) e `c_errors` (nome e tipos dos parâmetros). Os parâmetros são tipos valor ou
   referências em memória sem mapeamentos (`decl0_ok`, como os de funções públicas). Um evento
   tem no máximo três parâmetros `indexed` (`type/four-indexed`). Os nomes de eventos e erros
   entram nos nomes dos membros: são distintos entre si e dos demais membros
   (`type/event-function-same-name`, `type/event-error-same-name`), e uma local não pode
   tê-los (R-SHADOW, `restrict/shadow-event`). Neste incremento, eventos e erros são
   declarados no próprio contrato; os de nível de arquivo e os qualificados (`I.E`) entram
   com as declarações de nível de arquivo, junto com structs e enums.

2. **Log.** O estado mutável `Σ` ganha o log da transação (`ms_log`), em ordem de emissão.
   `S-Emit` avalia os argumentos, toma os valores profundos (`prof`) depois de todos
   avaliados e acrescenta `(this, ev, d⃗)` ao log. O log global `L` da especificação é a
   concatenação dos logs das transações bem-sucedidas: `TxSuccess` devolve os retornos e o log
   da transação, e quem guarda a sequência é a API `World`. Uma transação revertida não tem
   log, o que é a atomicidade de T5 [Calls: `test_eventsRolledBack`]. O log abstrato guarda os
   valores, inclusive os dos parâmetros `indexed`, e não os tópicos do EVM (o hash de um
   parâmetro `indexed` de tipo referência não é modelado).

3. **Erros customizados.** `revdata` ganha `RCustom sig ds`, em que `sig` é a assinatura
   canônica do erro (`Bad(uint256,(address,uint64))`, com structs como tuplas e enums como
   `uint8`), calculada em Rocq (`err_sig`). `revert E(e⃗)` e `require(c, E(e⃗))` avaliam os
   argumentos e tomam os valores profundos no fim; `require` avalia os argumentos mesmo quando
   a condição é verdadeira [Control: `test_requireEvaluatesArguments`]. `dval` passa de
   `State.v` para `Values.v`, ao lado de `revdata`.

4. **Ordem dos argumentos indexados (R-INDEXED-REF, restrição nova).** O gerador legado avalia
   os argumentos `indexed` antes dos demais e calcula logo o hash dos de tipo referência; o
   via-IR avalia da esquerda para a direita e calcula o hash no fim. Com `emit E(a, bump(a))`,
   em que `a` é um array em memória `indexed` e `bump` escreve nele, os tópicos diferem entre
   os geradores (`test_indexedReferenceTopic`). R-EFFECTS aceita esse programa, porque `a` é
   uma local estável. A restrição nova exige que, se um argumento de `emit` tem efeito,
   nenhum *outro* argumento corresponda a um parâmetro `indexed` de tipo referência
   (`restrict/indexed-reference-effect`). Os argumentos não indexados são codificados no fim
   nos dois geradores (`test_emitAfterArguments`), assim como os de um erro customizado
   (`test_customErrorAfterArguments`).

5. **Fuel.** Emitir um evento ou reverter com um erro customizado custa o tamanho dos valores
   profundos, checado com `dfits`, como nos retornos do 3c: um argumento com compartilhamento
   pode ter tamanho exponencial no heap.

6. **Forma concreta e elaboração.** `Surface.v` ganha `SsEmit`, `SsRevertErr` e
   `SsRequireErr`, e a sintaxe anotada, `SEmit`, `SRevertErr` e `SRequireErr`, separados de
   `SRevert`/`SRequire` (as provas existentes não mudam). A elaboração confere a aridade e elabora cada argumento para
   o tipo do parâmetro, inserindo a cópia de storage para memória como nas chamadas internas.

7. **API Haskell e motor PBT.** `World` guarda os eventos da última transação (`lastEvents`,
   vazio se ela reverteu) e o log global (`worldLog`, a sequência `L`); `Outcome` não muda,
   para não alterar quem só olha retornos. `Revert` ganha `RevertCustom sig ds`, mostrado como
   `TooLarge((alice, 101), 100)`. Os invariantes do motor PBT recebem o `World` e podem
   inspecionar `lastEvents`: um teste encontra um evento com o valor antigo numa variante com
   bug do exemplo e o reduz a duas chamadas.

8. **Teoremas.** T1–T5 e a completude absorvem as regras novas. Em T3, `prof` é total, e
   achar o evento ou erro decorre da tipagem; o log não tem invariante.

## Consequências

- Exemplo `examples/Catalog.sol`: os resultados dos testes Haskell foram confirmados no EVM
  nos dois geradores (`ExamplesF3bCatalogTest`), inclusive os tópicos dos parâmetros
  `indexed`. Os fatos novos estão em `tests/semantica/test/Events.t.sol`. O benchmark não
  mudou (cerca de 172 mil tx/s nesta máquina, o mesmo que a `main`).
- Strings em eventos e erros continuam fora até as strings.
- O modo estático (`Φ.static`) continua fora até as chamadas externas: sem elas, um evento só é
  emitido em funções não `view`, o que a tipagem garante (`type/view-emits`).
- Próximo incremento, na ordem do ADR 0006: `constant`/`immutable`.
