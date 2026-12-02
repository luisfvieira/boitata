# ADR 0034 — F13d: tamanho de array por constante e os itens pequenos

- **Status:** aceita (F13d, 2026-12-02)
- **Refina:** ADR 0010 (elaboração), ADR 0011 (arrays em storage), ADR 0015 (constantes),
  ADR 0019 (chamada de baixo nível), ADR 0020 (EDSL), ADR 0022 (parser), ADR 0024
  (R-CONST-EVAL), ADR 0033 (F13c)

## Contexto

Três itens da especificação ainda não tinham forma no núcleo. Com eles, o MiniSol da
especificação fica todo no núcleo:

- o tamanho de um array fixo dado por uma expressão constante (`uint64[SIZE]`, `uint8[2 ** 3]`).
  O parser rejeitava como "não suportado ainda" qualquer tamanho que não fosse um literal;
- `b.length` de um `bytesM`, que a forma anotada não representava porque o solc avalia `b`,
  com os efeitos e os reverts dele (`Arithmetic.t.sol`: `test_bytesLengthEvaluatesOperand`);
- o resultado de uma chamada de baixo nível guardado numa variável de estado
  (`(flag, ) = a.call("")`). A tipagem só aceitava uma local.

Os casos `accept/04-fixed-bytes` e `type/array-length-too-large` ficavam em `pendingCases`.

No solc 0.8.39 foram conferidos (corpus):

- **o que vale como tamanho.** Literais inteiros, constantes e operadores, inclusive uma
  constante `int8`, uma constante que usa outra declarada depois dela, a divisão inteira de
  constantes tipadas, literais hexadecimais e com expoente. Valem em variáveis de estado,
  campos, valores de mapeamento, locais, parâmetros e retornos
  (`accept/44-array-length-constant`);
- **o que é erro** ("Invalid array length, expected integer literal or constant expression"):
  - uma conversão, também no inicializador da constante (`type/array-length-conversion`,
    `type/array-length-constant-conversion`);
  - `?:`, `type(T).max`, um imutável, uma variável de estado, uma constante de outro contrato e
    uma constante `bytes1` (`type/array-length-ternary`, `-type-max`, `-immutable`,
    `-state-variable`, `-qualified`, `-bytes-constant`);
  - uma constante declarada depois da declaração que tem o tipo, inclusive depois de uma
    função que a usa numa local (`type/array-length-constant-later`);
- **erros de valor:** um tamanho negativo, zero, fracionário ou maior que `2^256 - 1`, e um
  resultado intermediário que não cabe no tipo da constante (`type/array-length-negative`,
  `-zero`, `-fractional`, `-literal-too-large`, `-too-large`, `-arith-error`).

No EVM, nos dois geradores, o resultado de `(flag, ) = a.call("")` é gravado em `flag` depois da
chamada: uma escrita do chamado em `flag`, reentrando, é sobrescrita (`Calls.t.sol`:
`test_lowLevelStateTarget`).

## Decisão

1. **Tamanhos (`slen`, `SyArrayC`).** `Surface.v` ganha `slen`: literal decimal, literal
   hexadecimal, nome, operador unário e operador binário, exatamente o que o solc aceita. Um
   tamanho que não é só um literal é `SyArrayC t l`. Não há conversão nem `?:` na gramática do
   tamanho; o parser rejeita o resto.

   A avaliação fica em `scope_c` (ADR 0033), que já percorre todos os tipos do contrato:
   - as constantes do contrato são substituídas (`inline_e`);
   - a expressão é avaliada com `seval`, a avaliação das partes de uma divisão (R-CONST-EVAL,
     ADR 0024). Uma conversão ou um nome que não é constante não tem valor, e um resultado que
     não cabe no seu tipo é erro;
   - o resultado precisa ser inteiro, de 1 a `2^256 - 1` (`len_ok`). Um tamanho sem valor fica
     `SyArrayC`, que `resolve` rejeita.

   No nível do arquivo não há constantes: só literais e operadores. `resolve` passa a conferir
   também os tamanhos literais (`len_ok`).

   A regra de ordem do solc fica no parser: uma constante usada num tamanho é declarada antes,
   no texto, da posição do uso. A forma concreta não guarda a ordem entre tipos de membros
   diferentes. Por isso o pretty-printer escreve as constantes antes das structs, e `canonical`
   põe as constantes primeiro.

2. **`b.length` de `bytesM`.** A elaboração escreve `(b == bytesM(0)) ? M : M`, no modo
   (checado ou não) do contexto (`bytes_len`). `b` é avaliado uma vez, numa comparação que não
   falha, e os dois ramos dão `M`. A disciplina de efeitos vê a mesma expressão `b`. O núcleo não
   ganha construtor; `elab_typed_mut` prova que a expressão tem tipo `uint8`.

3. **Resultado da chamada de baixo nível numa variável de estado.** Com `(x, ) = a.call(...)` e
   `x` fora do ambiente de locais, a elaboração escreve um bloco: a chamada liga a local oculta
   `#ok`, e depois `x = #ok` (`low_stmt`). O type checker confere que `x` é uma variável de estado
   `bool` gravável. Um imutável fora do construtor e uma constante são rejeitados. A ordem é a do
   solc: a chamada, e depois a gravação.

4. **Provas.** T1 a T6 e os teoremas da elaboração continuam sem `Admitted` e sem axiomas:
   - `elab_exp_sound` e `elab_exp_complete` têm o caso de `b.length`;
   - `elab_typed_mut` prova que a expressão `bytes_len` tem tipo `uint8`;
   - `scope_c` e `low_stmt` são funções usadas igualmente pela relação e pela função de
     elaboração.

5. **Haskell.**
   - **Parser.** Lê `t[e]` como `SyArray` (literal) ou `SyArrayC` (expressão constante). Um
     literal maior que `2^256 - 1` é erro de tipo. A regra de ordem compara a posição da
     constante com a do uso.
   - **Pretty-printer.** Imprime o tamanho como expressão e escreve as constantes antes das
     structs. Os golden e o contraexemplo exportado do Crowdfund mudaram só nessa ordem.
   - **EDSL.**
     - `bytesLen` dá `b.length` de um `bytesM`;
     - `lowCallIntoState` grava o resultado de uma chamada de baixo nível numa variável de
       estado. Um caminho como alvo é erro residual da montagem;
     - `ValidLength` limita o tamanho a `2^256 - 1` (caso `ill-typed/46`);
     - a EDSL não escreve tamanhos por constante: o tamanho é um número no tipo (`Array t n`).
   - **Gerador aleatório.** Usa `bytesLen`. O gerador de ida e volta gera tamanhos por
     expressão.

6. **Exemplo.** `examples/Ring.sol` é uma janela móvel de leituras:
   - os tamanhos `SIZE` e `HISTORY = SIZE * 2` são constantes;
   - `tag.length` dá a largura de um `bytes4`;
   - o resultado do aviso ao observador vai direto para `notified`.

   Tem `RingTest` (o tamanho da janela segue o número de leituras) e uma versão na EDSL. Os
   resultados esperados estão em `hs/solpbt-core/test` e foram confirmados no EVM em
   `tests/semantica/test/ExamplesF13.t.sol`.

## Consequências

- **`pendingCases`** fica vazio: todo o MiniSol da especificação tem forma no núcleo, e o parser
  não rejeita mais nada como "não suportado ainda".
- **Fora:** o que o solc também rejeita, e o que já estava fora do MiniSol (constantes de nível
  de arquivo, OUT-FREE-FUNCTION).
