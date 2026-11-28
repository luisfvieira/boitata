# ADR 0022 — F7: parser

- **Status:** aceita (F7, 2026-11-28)
- **Refina:** D6 do plano, ADR 0004 (especificação), ADR 0010 (forma concreta), ADR 0021 (pretty-printer)

## Contexto

A F7 entrega o parser: um arquivo `.sol` (MiniSol) vira a forma concreta de `coq/Surface.v`, que
a elaboração e o type checker extraídos conferem e levam à forma anotada que o interpretador
executa. O critério de pronto é a propriedade `parse ∘ pretty = id`, com erros claros para o
que está fora do escopo.

A gramática da especificação (`cap-sintaxe-concreta`) é maior que a forma concreta de Rocq: a
formalização da F3b ainda não tem `for`, `do`-`while`, tuplas, valores `string`, declarações de
nível de arquivo, nomes qualificados nem tamanho de array dado por constante.

## Decisão

1. **Pacote e etapas.** `hs/solpbt-syntax`: `SolPbt.Syntax.Parser` (megaparsec) lê o texto numa
   árvore concreta (`SolPbt.Syntax.Cst`) que segue a gramática toda; `SolPbt.Syntax.Lower` a leva
   à forma concreta de Rocq, com os nomes declarados à mão; `SolPbt.Syntax` junta as duas
   (`parseProgram`) e a elaboração extraída (`loadProgram`). Os erros (`Diagnostic`) têm posição,
   categoria (sintaxe, fora do MiniSol, restrição, não suportado ainda, tipo) e o identificador
   `R-*`/`OUT-*` da especificação. O executável `parse-check` confere arquivos.

2. **O que fica no parser.** Palavras reservadas e formas de recursos fora do MiniSol (`is`,
   `library`, `assembly`, `new C(...)`, `keccak256`, `tx.origin`, `abi`, `bytes`, ponto fixo,
   tipos função) e as restrições que só dependem da sintaxe e dos nomes declarados (R-CALLDATA,
   R-EVENT-ANON, R-HEX-STRING, R-ARRAY-LITERAL, R-ASSIGN-STMT, R-EXPR-STMT, R-TUPLE, R-LVALUE,
   R-CALL, R-NAMED-ARGS, R-CATCH-BYTES, R-FALLBACK-ARGS, R-INTERFACE-RECEIVE, R-PRAGMA e R-SHADOW
   dos nomes predefinidos). O pragma de versão precisa admitir o solc 0.8.39. As restrições
   semânticas (R-EFFECTS, R-SHADOW em geral, R-STORAGE-RETURN etc.) ficam com a elaboração, que
   não diz o motivo; algumas formas comuns ganham uma dica (`send`/`transfer` →
   OUT-ADDRESS-MEMBER, valor de `push()` → R-PUSH).

3. **Açúcares e nomes.** `uint`/`int`, unidades, expoentes, `_` em números, escapes e literais
   adjacentes são resolvidos na leitura; `x++` e `++x` viram `x += 1`; argumentos nomeados de
   construtores de struct são reordenados pelos campos. `E.V` com `E` enum do contrato é
   `SxEnumVal`; `D(a)` com `D` contrato, interface ou enum é `SxConv`; `address(this)` é
   `SxEnv EvThis`; `(bool ok, ) = a.call{value: v}("")` e `(ok, ) = ...` são `SsLow`.

4. **Laços.** `for` e `do`-`while` viram `while` com a mesma execução. Sem `continue` próprio,
   `for (st0; e; st2) st` é `{ st0; while (e) { st; st2 } }` e `do st while (e)` é
   `while (true) { st; if (!e) break; }`. Com `continue`, o corpo fica num laço de uma volta,
   `while (true) { st'; break; }`, em que o `continue` vira `break` (o pós-comando ou a
   condição executa a seguir); se o corpo também tem `break` próprio, ele atribui `true` a uma
   local nova (`$brkN`, um nome que não aparece no texto), testada depois do laço interno. O corpo
   continua num bloco próprio, com o mesmo escopo. A equivalência está confirmada no EVM
   (`tests/semantica/test/Loops.t.sol`, contra a leitura impressa `LoopsWhile.sol`, gerada pelos
   testes) e no interpretador extraído, com os mesmos valores.

5. **Membros resolvidos pelo tipo.** O parser não sabe o tipo de `e`: `e.length` e `e.balance`
   são sempre `SxLength` e `SxBalance`, e `e.push(...)` e `e.pop()` como comandos são sempre
   `SsPush` e `SsPop`. A elaboração (`coq/Elab.v`) os lê como o campo de uma struct
   (`EL_LengthField`, `EL_BalanceField`: o tipo de `e` é uma struct e a leitura principal não
   tipa) e como a chamada externa a `push` ou `pop` (`ES_Push0Ext`, `ES_PushExt`, `ES_PopExt`:
   `e` tem tipo contrato). As regras são exclusivas com as principais, e as provas de correção e
   completude da elaboração e da tipagem do resultado foram estendidas
   (`accept/37-member-names`).

6. **Não suportado ainda.** O que é MiniSol mas não tem forma em `Surface.v` é rejeitado com a
   categoria própria, nomeando o recurso: tuplas (exceto a forma da chamada de baixo nível),
   valores `string` (inclusive literais fora das mensagens de `require`/`revert`), declarações de
   nível de arquivo, nomes qualificados, tamanho de array dado por constante ou expressão e
   `catch Error(string memory x)` com o nome. Um incremento futuro da formalização os
   acrescenta.

7. **A propriedade.** O pretty-printer escreve do mesmo jeito algumas árvores diferentes, e o
   parser escolhe uma: a propriedade é `parseProgram (renderProgram p) == Right (canonical p)`,
   com `canonical` (`SolPbt.Syntax`) normalizando literais negativos (`-5` é `-(5)`),
   `SxConv SyAddrPay` (é `payable(e)`), `address(this)`, campos chamados `length`/`balance`,
   `push`/`pop` externos como comandos e o nome de `receive`/`fallback`. Os programas da EDSL
   já estão na forma canônica.

## Verificação

- `cabal test solpbt-syntax`:
  - a propriedade em 300 contratos aleatórios da EDSL e em 1000 programas de um gerador da forma
    concreta que cobre a sintaxe toda;
  - os arquivos golden lidos de volta, que dão os programas da EDSL e o `Showcase`;
  - o corpus `tests/minisol` (cada caso conferido com o cabeçalho; os casos com recursos não
    suportados ainda estão listados) e `examples/`;
  - testes unitários e a reescrita dos laços no interpretador.
- `tests/semantica/test/Loops.t.sol` nos dois geradores.

## Consequências

- Programas MiniSol escritos em Solidity podem ser executados pelo interpretador extraído; a CLI
  da F10 usará `loadProgram`.
- A base de confiança inclui o parser (Haskell, sem prova), como já previa o plano; a reescrita
  dos laços é a única transformação de comandos fora do Rocq, e está confirmada no EVM.
- Os teoremas não mudam; a elaboração aceita mais programas (campos chamados `length` e
  `balance`, funções externas `push` e `pop`).
