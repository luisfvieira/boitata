# ADR 0032 — F13b: tuplas

- **Status:** aceita (F13b, 2026-12-01)
- **Refina:** ADR 0004 (escopo do MiniSol: tuplas), ADR 0006 (formalização em incrementos),
  ADR 0010 (elaboração), ADR 0018 (chamadas externas), ADR 0020 (EDSL), ADR 0022 (parser),
  ADR 0031 (F13a)

## Contexto

A especificação já incluía tuplas desde a F1: funções com vários retornos, `return (e1, ..., en)`
e desestruturação em declarações e atribuições (R-TUPLE). O núcleo Rocq aceitava no máximo um
retorno por função (`wt_fun`), e o parser rejeitava as tuplas como "não suportadas ainda". Por
isso dez casos do corpus ficavam em `pendingCases`. Este é o segundo incremento da F13.

No solc 0.8.39 foram conferidos (corpus):

- os retornos convertem implicitamente para os tipos declarados na desestruturação
  (`accept/42-tuples-destructuring`). Uma conversão que estreita é erro
  (`type/tuple-decl-narrowing`);
- um componente pode ser omitido em qualquer posição, inclusive a primeira. Um componente
  omitido de uma tupla tem o tipo móvel, então `(a, ) = (1, 2 ** 300)` é erro
  (`type/tuple-omitted-invalid-literal`);
- os dois lados têm o mesmo número de componentes (`type/tuple-component-count`,
  `type/tuple-call-single-return`), e `return` tem tantos valores quanto os retornos
  (`type/return-tuple-count`);
- uma desestruturação tem pelo menos um alvo (`type/tuple-no-targets`);
- `return;` numa função com retornos é erro (`type/return-without-values`, já no corpus);
- o solc aceita tuplas aninhadas, tupla como ramo do condicional, o mesmo alvo duas vezes e
  caminhos como alvos. O MiniSol já os excluía (R-TUPLE).

No EVM, nos dois geradores (`tests/semantica/test/Tuples.t.sol`):

- todos os componentes são avaliados antes de qualquer gravação, então `(x, y) = (y, x)` troca
  tipos valor (`test_tupleSwapValues`), e o `return` de tupla avalia tudo antes de gravar os
  retornos (`test_tupleReturnBeforeWrite`);
- os componentes são avaliados da esquerda para a direita (`test_tupleComponentsLeftToRight`);
- um componente omitido é avaliado (`test_tupleOmittedEvaluated`);
- numa atribuição com origem em storage de tipo referência (struct, array, `string`), as
  gravações são feitas **da direita para a esquerda** e a origem é lida **na gravação**:
  `(s, s2) = (s2, s)` deixa as duas structs com o valor antigo de `s`, e o mesmo vale para duas
  strings (`test_tupleStorageRightToLeft`).

Além disso, uma sondagem mostrou que os geradores divergem quando a origem está em storage e o
alvo é uma local em memória: em `(m, s) = (s, s2)`, o legado copia `s` para a memória ao avaliar
o componente, e o via-IR ao gravar `m`, depois de `s := s2`.

## Decisão

1. **Núcleo.** `SCall f args xs` e `SExt ... args xs` ligam os retornos às locais novas de `xs`
   (`option ident`, `None` para um retorno descartado; `xs = []` descarta todos). A semântica usa
   o `bind_opt` do `try`, e a tipagem exige nomes novos e distintos e um nome ou `None` por
   retorno (como em `W_Try`). `wt_fun` e `iface_ok` aceitam qualquer número de retornos, e
   `W_Ext` deixa de exigir no máximo um. Na forma anotada, `return;` vale também numa função
   com retornos e encerra a função com os valores correntes. A elaboração o produz para o
   `return` de tupla e rejeita o `return;` do programa numa função com retornos
   (`ES_Return0`), como o solc. Não há expressão de tupla nem tipo tupla na forma anotada.

2. **Elaboração.** `Surface.v` ganha `SsDeclTup ds src`, `SsAssignTup xs src` e
   `SsReturnTup es`, com `src` uma chamada (`TuCall`) ou uma tupla (`TuList`). `return f()`
   com vários retornos continua `SsReturn`. As formas novas viram formas existentes:
   - **atribuição a partir de uma tupla:** um bloco que avalia cada componente numa local oculta
     `#t_i`, todas antes de qualquer gravação, e depois grava cada uma no seu alvo. Um
     componente omitido vai para uma local do tipo móvel;
   - **atribuição a partir de uma chamada:** um bloco com a chamada ligando `#t_i`, seguido das
     gravações com a conversão de `coerce_store`;
   - **`return` de tupla ou de chamada:** como a atribuição, com os retornos da função como
     alvos, seguida de `return;`;
   - **declaração a partir de uma tupla:** declarações em sequência. Os componentes são
     elaborados no ambiente anterior, então nenhum vê as variáveis novas, e a ordem de
     avaliação é a mesma. Um componente omitido vai para um bloco com uma local oculta;
   - **declaração a partir de uma chamada:** a chamada liga `#d.x`, seguida das declarações de
     `x` com a conversão de `coerce_pass`.

   A declaração vira vários comandos, então a sequência a trata à parte: `elab_seq` recebe a
   função `elab_decltup`, e `elab_ss` ganha a regra `ESS_DeclTup`. Os componentes de uma tupla
   formam um grupo não ordenado, e a elaboração confere R-EFFECTS sobre eles (`group_all`),
   porque o type checker só vê declarações separadas. Parâmetros e retornos sem nome ganham
   nomes ocultos distintos (`#p_i`, `#r_i`) em `prep`: com vários retornos sem nome, o nome vazio
   se repetiria. Os nomes ocultos têm `#`, que não aparece em identificadores do Solidity. Os
   teoremas de correção da elaboração foram estendidos (`elab_tcall_correct`,
   `elab_decltup_sound`, `elab_decltup_complete` e os lemas `complete_*`).

3. **R-TUPLE-REF (nova).** Numa atribuição cuja origem é uma tupla, os componentes são de tipo
   valor, sem `string`. Com isso a gravação da direita para a esquerda, a leitura da origem em
   storage na gravação e a divergência entre os geradores não são observáveis: tipos valor são
   lidos na avaliação, e os alvos são nomes distintos. A declaração, o `return` e a atribuição a
   partir de uma chamada não têm a restrição: na declaração e no `return` nada grava em storage
   entre a avaliação e a ligação, e os retornos de uma chamada são valores novos. A elaboração
   confere a restrição (`word_res`). O parser a nomeia na dica do erro.

4. **Provas.** T1 a T6 continuam sem `Admitted`. `bind_opt_ok`, do `try`, cobre as ligações de
   `SCall` e `SExt`, e `tenv_opt_mono` mostra que elas só estendem Γ. O QuickChick gera chamadas
   com ligações a uma função interna de dois retornos e chamadas externas com ligação.

5. **Haskell.**
   - **Parser.** Lê as três formas. Uma tupla fora de `return` e da desestruturação, uma tupla
     aninhada e a atribuição composta a uma tupla são R-TUPLE. Uma desestruturação sem alvos é
     erro de sintaxe. `canonical` lê uma tupla de um componente como a expressão.
   - **Pretty-printer.** Imprime as formas novas, inclusive componentes omitidos (`(a, , c)`).
   - **EDSL.** Funções com vários retornos e os combinadores:
     - `rets`, para devolver uma tupla;
     - `callTup` e `extTup`, para declarar uma local por retorno;
     - `assignTup`, para atribuir, com `fromCall`, `fromExt`, `tupleOf` e `Skip`.

     R-TUPLE-REF é a restrição de tipo `TupleComps` em `tupleOf`. Que os alvos são nomes e
     distintos fica como erro residual da montagem. Casos novos em `ill-typed/` (10, 40 a 42).
   - **Gerador aleatório.** Uma função interna com dois retornos e uma pública, desestruturação,
     trocas de locais e atribuição de retornos a variáveis de estado, por chamada interna e
     externa.

6. **Exemplo.** `examples/Pool.sol` é uma reserva de troca entre dois saldos contábeis, com
   `Router`, `PoolTest` (invariante do produto das reservas) e uma versão na EDSL. Os resultados
   esperados estão em `hs/solpbt-core/test` e foram confirmados no EVM em
   `tests/semantica/test/ExamplesF13.t.sol`.

## Consequências

- **`pendingCases`.** Saem os casos `accept/01`, `02`, `03`, `08`, `09`, `16`, `21`, `24` e
  `30`. O `accept/04-fixed-bytes` continua pendente, agora só por `b.length` de `bytesM`, que a
  elaboração rejeita com uma dica que nomeia o recurso. A conferência de `pendingCases` passou a
  aceitar essa dica.
- **Fora:** tuplas aninhadas, tupla como ramo do condicional, alvos que são caminhos ou repetidos
  (R-TUPLE), e atribuição a partir de uma tupla com componentes de tipo referência ou `string`
  (R-TUPLE-REF).
- **`return;` na forma anotada.** A tipagem aceita mais programas que o solc. A restrição do solc
  vive na elaboração, como R-STORAGE-INIT e outras.
