# ADR 0016 — F3b, incremento 6: modificadores

- **Status:** aceita (F3b, incremento 6, 2026-11-26)
- **Refina:** ADR 0006 (ordem dos incrementos e mudança esperada no juízo de comandos), ADR 0010
  (elaboração em Rocq)

## Contexto

Pela ordem do ADR 0006, depois de `constant`/`immutable` vêm os modificadores. A Parte II da
especificação os definia com uma continuação Ψ = ⟨y⃗; mi⃗; B⟩ no juízo de comandos: o `_`
executava o restante da cadeia de modificadores e o corpo por um juízo próprio, ⇓_F. O
ADR 0006 previa essa mudança estrutural: todo juízo de comandos e todas as provas passariam a
carregar a continuação.

Antes de formalizar, os fatos foram conferidos. No EVM, nos dois geradores
(`tests/semantica/test/Modifiers.t.sol`): os argumentos de um modificador são avaliados na
entrada dele, depois do código que o modificador anterior executou antes do `_`, e podem ler
os retornos (que ainda valem o padrão); argumentos em memory são compartilhados; argumentos
em storage para parâmetros em memory são copiados; as locais do modificador sobrevivem ao
corpo; os modificadores rodam em chamadas internas; o mesmo modificador pode ser aplicado
duas vezes; e os do construtor rodam depois dos inicializadores. No solc 0.8.39: o `_` não
pode estar em `unchecked`; um modificador não atribui imutáveis, nem no construtor; o corpo
de um modificador não vê os parâmetros da função; e um modificador é conferido mesmo sem uso.

## Decisão

1. **Expansão na elaboração.** Em vez da continuação, a elaboração expande a cadeia de
   modificadores no corpo de cada função e do construtor (`expand`, em `prep`). A aplicação
   `m(a⃗)` vira `SMod q⃗ a⃗ B`, em que `B` é o corpo de `m` com o `_` substituído por
   `SPlace` com o restante da cadeia e, no fim, o corpo da função. Os parâmetros e as locais
   de cada instância recebem nomes únicos, `m#i.x` (um identificador não contém `#`); os
   argumentos não são renomeados. A forma anotada ganha só esses dois comandos, com uma
   regra cada: `SMod` avalia os argumentos, liga os parâmetros e executa o corpo como um
   bloco; `SPlace` executa o restante como um bloco; nos dois, um `return` encerra só aquela
   parte (`catch_ret`: `ret` vira `norm`). O juízo de comandos não muda de forma, e T1, T2
   e T5 continuaram provados sem alteração nas provas. É o mesmo caminho das constantes
   (ADR 0015): a elaboração reescreve, e a semântica fica pequena.

2. **Tipagem.** O contexto κ ganha `k_mod`: no corpo de uma instância, `kmod` zera os
   retornos (só `return;`), sai de laço e de `unchecked`, proíbe atribuir imutáveis e
   guarda os retornos e o `k_ctor` da função, que o `SPlace` restaura (`kplace`). `W_Place`
   exige `k_mod ≠ None`, fora de laço (R-PLACEHOLDER) e fora de `unchecked`. `W_Mod` trata
   os argumentos como um grupo (R-EFFECTS) e exige parâmetros frescos. Em T3, `rets_ok`
   passa a valer também para os retornos guardados em `k_mod`.

3. **Verificações da forma concreta.** O corpo de cada modificador é conferido uma vez,
   isoladamente e com os nomes originais, por uma função privada `#m`, nunca chamada, que
   aplica `m` aos seus próprios parâmetros com o `_` vazio (`mod_check`). Assim um
   modificador não usado também é conferido, o corpo não vê os parâmetros das funções e
   R-SHADOW vale para os nomes do modificador. Em `tdecls_ok`: os nomes dos modificadores
   são distintos dos demais membros e das locais, e cada modificador tem exatamente um `_`.
   Um `_` fora de um modificador não se elabora; um nome de modificador desconhecido faz
   `prep` falhar; a aridade errada falha na elaboração dos argumentos.

4. **Especificação.** A seção de modificadores da Parte II passa a definir a expansão e as
   regras S-Mod e S-Placeholder; Ψ fica só com os retornos, e ⇓_F com o corpo já expandido.
   F-Fun (3), F-Mod e o placeholder ganharam as condições conferidas no solc.

5. **API Haskell.** `SolPbt.Core.Build` ganha `modifier`, `placeholder`, `withModifiers`,
   `mods` e `ctorMods`. A função `#m` aparece nos erros como `modifier m`.

## Consequências

- Exemplo `examples/Timelock.sol`: guardas com erros customizados, uma trava em volta do
  `_`, código depois do `_` que roda mesmo quando o corpo faz `return`, um `return` no
  modificador que pula o corpo, uma local do modificador que sobrevive ao corpo, um
  modificador numa função interna e outro no construtor. Os resultados dos testes Haskell
  foram confirmados no EVM nos dois geradores (`ExamplesF3bTimelockTest`). O motor PBT
  encontra uma variante com bug (`setDelay` aplica `validDelay(delay)`, que confere o atraso
  antigo) e reduz o contraexemplo a um único `setDelay(1000001)` do dono.
- O gerador do QuickChick passa a pôr o corpo de metade das funções `f` numa instância de
  modificador, com comandos antes e depois do `_`.
- `msg.value` em modificadores (F-Fun (6)) fica para o próximo incremento, na ordem do
  ADR 0006: ether e `payable`.
