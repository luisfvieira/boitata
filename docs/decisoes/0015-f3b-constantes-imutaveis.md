# ADR 0015 — F3b, incremento 5: constantes e imutáveis

- **Status:** aceita (F3b, incremento 5, 2026-11-26)
- **Refina:** ADR 0006 (ordem dos incrementos), ADR 0010 (elaboração em Rocq)
- **Completada por:** ADR 0024 (avaliação das partes de uma divisão, R-CONST-EVAL)

## Contexto

Pela ordem do ADR 0006, depois dos eventos e erros customizados vêm as variáveis `constant` e
`immutable`. A especificação já tinha T-Const, T-Imut, L-Imut e F-Var. Antes de formalizá-las,
os fatos foram conferidos no solc 0.8.39 e no EVM, e três deles mudaram o desenho:

1. Uma constante não é um valor: é a sua expressão, avaliada no contexto de cada uso. Num
   bloco `unchecked`, `B` com `B = A + 1` e `A : uint8 = 255` vale 0; fora dele, reverte com
   `Panic(0x11)`. A implantação não reverte, e as operações têm os tipos da expressão:
   `uint16 W = H + H` com `H : uint8 = 200` transborda em `uint8`
   (`tests/semantica/test/Constants.t.sol`, nos dois geradores).
2. O solc avalia na compilação toda divisão ou resto cujos dois operandos são formados só por
   literais, constantes e operadores, em qualquer lugar do programa e mesmo em `unchecked`,
   e rejeita o programa se o divisor é zero ou se um resultado intermediário não cabe no tipo.
   Nessa avaliação, deslocamentos e `~` não truncam. Conversões explícitas e `?:` não são
   avaliados (`type/constant-division-by-zero`, `constant-modulo-zero`,
   `constant-arith-error`, `constant-shift-error`, `constant-bitnot-error`).
3. Ler uma imutável exige `view`, e não `pure` como a especificação dizia, exceto quando o
   inicializador da imutável é um literal (`type/immutable-read-pure`).

## Decisão

1. **Constantes na elaboração.** `svar_decl` ganha o tipo (`VkVar`, `VkConst`, `VkImmut`).
   Antes de elaborar o contrato, `prep` substitui cada uso de uma constante pelo nó
   `SxConst x t e`, em que `e` é a expressão da constante com as constantes dela também
   substituídas. A elaboração de `SxConst` é a de `e`, convertida implicitamente para `t`, no
   contexto do uso (com o modo `unchecked` dele). As constantes saem das variáveis, e uma
   constante pública ganha o getter como uma função `external pure` que a devolve. A forma
   anotada, a semântica e os teoremas T1–T5 não mudam. A declaração é conferida à parte
   (`const_ok`): tipo valor, inicializador obrigatório que é uma expressão constante e que se
   elabora para o tipo declarado. Uma dependência cíclica esgota o fuel da substituição. As
   constantes entram nos nomes distintos do contrato, e uma local não pode ter o nome de uma
   (R-SHADOW, `restrict/shadow-constant`).

2. **Divisões avaliadas.** Na regra da divisão, a elaboração confere `div_ok`: se os dois
   operandos são formados por literais, `SxConst` e operadores (`evaluable`, na forma
   concreta), a expressão anotada é avaliada por `ceval`, com precisão arbitrária e exigindo
   que cada resultado caiba no seu tipo. O nó `SxConst` existe para isso: depois da
   substituição, ainda se sabe o que era uma constante. O MiniSol rejeita um pouco mais que o
   solc (restrição nova **R-CONST-EVAL**): avalia toda constante, mesmo com conversão ou `?:`
   no inicializador (`restrict/constant-conversion-divisor`), e exige que a própria divisão
   caiba no tipo (`M / -1` com `M : int8 = -128`, `restrict/constant-division-overflow`).

3. **Imutáveis no núcleo.** `var_decl` ganha `vd_immut`. O contexto dos comandos ganha
   `k_ctor`, verdadeiro só no corpo do próprio construtor, e a atribuição e o `delete` ganham
   a premissa `imm_target C lv = true -> k_ctor k = true` (L-Imut). Imutáveis são tipos valor,
   então só aparecem como alvo inteiro. A semântica não muda: uma imutável fica no storage
   como as demais variáveis, vale o padrão antes de ser atribuída e pode ser atribuída várias
   vezes no construtor, inclusive em laços; funções chamadas pelo construtor leem o valor
   corrente. Ler uma imutável é `view` (T-Imut corrigida); o caso em que o solc aceita `pure`
   (inicializador literal) vira a restrição nova **R-IMMUT-PURE**
   (`restrict/immutable-literal-pure`).

4. **API Haskell.** `SolPbt.Core.Build` ganha `constant` e `immutable`. O getter de uma
   constante pública é uma função comum para `query`/`getter`; `readVar` lê imutáveis do
   storage.

## Consequências

- Exemplo `examples/FeeVault.sol`: constante pública, constantes que dependem de outras (uma
  divisão avaliada na compilação), constante em `unchecked`, imutáveis atribuídas no
  construtor (uma delas num desvio) e com inicializador. Os resultados dos testes Haskell
  foram confirmados no EVM nos dois geradores (`ExamplesF3bFeeVaultTest`). O motor PBT
  encontra uma variante com bug (divide antes de multiplicar) com um invariante que lê a
  imutável e a constante pelos getters, e reduz o contraexemplo ao depósito mínimo.
- O comprimento de array fixo dado por uma constante (`uint256[N]`) ainda não é aceito: a
  forma concreta de Rocq só tem comprimentos literais, e o solc avalia o comprimento com as
  mesmas regras das divisões. Fica para um incremento próximo.
- Constantes `string` esperam as strings, e constantes de nível de arquivo continuam fora
  (`OUT-FREE-FUNCTION`).
- Próximo incremento, na ordem do ADR 0006: modificadores.
