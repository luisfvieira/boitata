# ADR 0021 — F6: pretty-printer

- **Status:** aceita (F6, 2026-11-27)
- **Refina:** D11 do plano, ADR 0010 (forma concreta), ADR 0020 (EDSL)

## Contexto

A F6 entrega o pretty-printer: a árvore do programa vira Solidity 0.8.x. O critério de pronto é
ter golden tests e todo código gerado compilar com o `solc` no CI. O pretty-printer é a saída da
EDSL para o mundo do Solidity (relatórios, export de contraexemplos, teste diferencial da F9) e
o inverso do parser da F7 (`parse ∘ pretty = id`).

## Decisão

1. **Entrada: a forma concreta.** O pretty-printer imprime a árvore de `coq/Surface.v`
   (`Sprogram`), e não a forma anotada. É o que a EDSL produz e o que o parser da F7 vai
   produzir, então a propriedade `parse ∘ pretty = id` fica num tipo só. A forma anotada não
   tem as conversões implícitas, os nomes de structs nem as constantes, e imprimi-la exigiria
   desfazer a elaboração. Os construtores que só a elaboração produz (`SxConst`, `SsMod`,
   `SsPlace`) são impressos como a constante, um bloco com os parâmetros declarados e um bloco.

2. **Pacote.** `hs/solpbt-syntax`, módulo `SolPbt.Syntax.Pretty` (`renderProgram`,
   `prettyProgram`, `prettyContract`, `prettyExpr`, `prettyStmt`, `prettyType`), com a
   biblioteca `prettyprinter`. O layout é determinístico: quatro espaços de recuo, um comando
   por linha, expressões e assinaturas numa linha só. O cabeçalho é
   `// SPDX-License-Identifier: UNLICENSED` e `pragma solidity ^0.8.27;`
   (`require(c, E())` exige o 0.8.27 no gerador legado).

3. **Parênteses.** As expressões seguem a tabela de precedência do Solidity
   (`cap-sintaxe-concreta`), com os parênteses necessários e mais três: a base de `**` com um
   operador prefixo (`(-a) ** 2`), o menos aplicado a um menos (`-(-a)`, porque `--a` é o
   decremento) e um `new` indexado (`(new uint256[](n))[0]`). Os casos sem parênteses de que
   o pretty-printer depende (`a + b << c`, `a | b ^ c & d`, `a & b == c`, associatividade de
   `-`, `%`, `**` e do condicional, `&&` antes de `||`) estão confirmados no EVM
   (`test_precedenceBitwiseShift`, `test_precedenceAssociativity`,
   `test_precedenceCondUnaryNew`, em `tests/semantica/test/Pretty.t.sol`).

4. **`else` pendente.** Um `if` sem `else` no fim do ramo `then` de outro `if` (direto ou no
   corpo de um `while`) ganha um `else {}` explícito, que a leitura devolve como o bloco
   vazio: `if (a) if (b) x; else {} else y;`. Corpos que não são blocos ficam na linha
   seguinte, sem chaves, para não mudar a árvore.

5. **Localizações.** `SyMem t` é `t memory`; um tipo referência sem marcador (mapeamento,
   array ou struct do contrato) numa local, num parâmetro ou num retorno é `storage`.
   Variáveis de estado, campos, eventos e erros não têm localização.

6. **Literais e strings.** Um hexadecimal é impresso com exatamente os seus `d` dígitos.
   Strings escapam `"`, `\` e os bytes fora do ASCII imprimível (`\xNN`).

## Divergências encontradas

Compilar os contratos aleatórios da EDSL impressos mostrou dois programas que a elaboração
aceitava e o `solc` rejeita (violações de P1). Os dois foram corrigidos no Rocq, na
especificação e na EDSL, com casos no corpus:

- **Literais de endereço.** Um hexadecimal de 39 a 41 dígitos é um literal de endereço no
  `solc`, de tipo `address`: nunca vira `bytes20` nem inteiro, e é um erro sem o checksum
  certo ou sem exatamente 40 dígitos. A elaboração (`hex_ok`, regra T-Hex) passa a rejeitá-lo
  (R-ADDRESS-LITERAL; `type/hex-address-like`, `type/bytes20-hex-literal`). A EDSL escreve um
  literal `bytes20` como `bytes20(uint160(z))`.
- **Literal à esquerda de `bytesM`.** O `solc` tipa uma operação binária pelo operando da
  esquerda, e um literal não tem operadores com `bytesM`: `0x01 | b` e `0 == b` são erros,
  `b | 0x01` e `b == 0` não. A elaboração (`lit_left_ok` em `elab_common`, função `bin`)
  passa a rejeitar o literal à esquerda (`type/literal-left-bytes`,
  `type/literal-left-bytes-compare`; `accept/04-fixed-bytes`), e a EDSL escreve esse literal
  com o tipo explícito.

O gerador de contratos da EDSL passa a usar também `bytes20` e `bytes32`, e foi movido para a
sub-biblioteca pública `solpbt-edsl:gen` (`SolPbt.EDSL.Gen`), usada pelos testes da EDSL e pelo
`pretty-gen`.

## Verificação

- Golden tests (`cabal test solpbt-syntax`): os 14 exemplos da EDSL e um programa escrito na
  forma concreta (`Showcase`: `receive`, `fallback`, as três formas da chamada de baixo nível,
  `try` com todas as cláusulas, o `else` pendente, escapes, ponteiros de storage) em
  `hs/solpbt-syntax/test/golden/`; todos passam na elaboração. Testes unitários conferem os
  parênteses, o `else` pendente, literais, strings e localizações.
- `scripts/check-pretty.py`: os arquivos golden e 300 contratos aleatórios da EDSL impressos
  (`cabal run pretty-gen`) compilam com o `solc` 0.8.39, legado e via-IR; e os 79 testes dos
  exemplos no EVM (`tests/semantica/test/Examples*.t.sol`) passam, nos dois geradores, contra
  os exemplos impressos, que substituem os de `examples/` pelo remapeamento do Foundry. No CI,
  o job Haskell gera os contratos e o job `pretty` os confere.

## Consequências

- A F7 lê o que o pretty-printer escreve: a propriedade `parse ∘ pretty = id` vale sobre a
  forma concreta, com o `else {}` explícito lido como o bloco vazio.
- Os teoremas não mudam; a elaboração ficou mais restrita (dois casos a menos aceitos), e as
  provas de correção da elaboração foram ajustadas.
