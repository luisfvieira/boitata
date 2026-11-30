# ADR 0027 — Atribuição composta avalia o lado direito antes do lugar

- **Status:** aceita (F11a, 2026-11-29)
- **Refina:** ADR 0010 (elaboração), ADR 0024 (teste diferencial)

## Contexto

A elaboração escrevia `lv op= e` como `lv := lv op e` (ADR 0010). S-Atr avalia o lado direito
antes do lugar, mas o lado direito `lv op e` lê `lv` antes de avaliar `e`, então as
subexpressões do lugar eram avaliadas antes de `e`. Os dois geradores do `solc` fazem o
contrário: avaliam `e`, depois o lugar (uma vez), leem, operam e gravam.

R-EFFECTS já garante que essa diferença não muda o estado: se `e` tem efeito, `lv` é um nome, e
um lugar com efeito não passa na regra. Mas, quando `e` e o lugar falham, a falha relatada
difere. O teste diferencial achou o caso (`check-difftest.py -n 2000 --seed 12`, programa
`Gen79`): em `sMap[this.f1_1(t)] += uint256(30) ** 113`, a chamada externa reverte com
`Error("self")` e a potência transborda. Os dois geradores relatam `Panic(0x11)`, e o
interpretador relatava `Error("self")`. A especificação (seção "O que o modelo não cobre") e
`check-difftest.py` admitem dados de revert diferentes só no gerador legado, então o via-IR
acusava divergência. Foram consideradas duas opções:

1. corrigir a semântica, com uma forma própria para a atribuição composta no núcleo;
2. ampliar o texto da especificação e a classificação do script para o via-IR, o que também
   esconderia bugs reais nos dados de revert do via-IR.

## Decisão

1. **Opção 1.** O núcleo ganha `SOpAssign op τ m lv e` (`lv ⊕= e`), com a operação anotada
   (`⊕`, o tipo `τ` e o modo `m` de `lv ⊕ e`). S-AtrOp avalia `e`, depois o lugar `lv` uma
   vez, lê o lugar (`carrega`), calcula `op_m(⊕, τ, v1, v2)` e grava. Uma falha da operação
   reverte depois do lugar, e a gravação em modo estático, depois da operação.
   `tests/semantica/test/Compound.t.sol` confirma a ordem nos dois geradores: com as duas
   falhas, `Panic(0x11)`; o lugar falhando antes de uma divisão por zero; e o índice do lugar
   avaliado uma vez.

2. **Tipagem e efeitos inalterados.** W-AtrOp tem as premissas de W-Atr com o lado direito
   `lv ⊕ e`: o programa aceito e a mutabilidade são os mesmos de antes, e R-EFFECTS continua
   olhando o grupo `{lv, e}`. O type checker usa a mesma função para as duas formas
   (`check_assign`).

3. **Elaboração.** `lv op= e` continua elaborado como `lv op e` no tipo de `lv`. O resultado é
   sempre um `EBin` com `lv` à esquerda, e os componentes dele formam o `SOpAssign`
   (`ES_OpAssign`). `lv++` e `lv--` chegam como `lv += 1` e `lv -= 1` e usam a mesma forma.

4. **Provas.** T1, T2 e a localidade não precisaram de mudança. T3 ganha o caso S-AtrOp
   (`load_ok`, `binop_safe` e `store_place_ok`), o type checker ganha
   `check_assign_complete`, e a elaboração muda só `elab_opassign_sound`. Os teoremas
   continuam fechados no contexto global.

## Consequências

- O interpretador relata a mesma falha que os dois geradores numa atribuição composta. A
  ressalva "dados de revert com várias falhas" volta a valer só para o gerador legado, como
  dizem a especificação e o script.
- O lugar de `lv op= e` é avaliado uma vez, e não duas.
- A forma anotada à mão dos testes (`SolPbt.Core.Build.Annotated`: `+=:` e `-=:`) escreve
  `SOpAssign`.
