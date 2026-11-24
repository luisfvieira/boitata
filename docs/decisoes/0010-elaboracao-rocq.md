# ADR 0010 — Elaboração da forma concreta para a anotada em Rocq

- **Status:** aceita (F3b, 2026-11-24); implementada no incremento 2 da F3b (2026-11-24)
- **Resolve:** a pendência do ADR 0006 (item 3) e do ADR 0009
- **Refina:** seção 3 do PLANO (teoremas), fases F3, F5 e F7

## Contexto

A sintaxe Rocq é a forma anotada da especificação: literais com tipo, operações com tipo e
modo, conversões implícitas explícitas e nomes resolvidos (ADR 0006). Quem produz essa forma
é a elaboração, que calcula o tipo dos literais e o tipo comum, insere as conversões
implícitas, escolhe o modo pelo bloco `unchecked` e resolve os nomes. Sem ela em Rocq, a F5
(EDSL) e a F7 (parser) teriam cada uma uma elaboração em Haskell, fora da prova, e um erro
nela mudaria o significado do programa antes de qualquer teorema valer. Os exemplos Haskell
hoje escrevem a forma anotada à mão (`litT`, `binT`, `conv` em `SolPbt.Core.Build`).

## Decisão

1. **A elaboração é escrita e provada em Rocq e extraída**, como o type checker.
   - `coq/Surface.v`: a sintaxe concreta abstrata do MiniSol (literais sem tipo, decimais e
     hexadecimais com o número de dígitos; operadores sem tipo nem modo; `lv op= e`;
     `type(T).min`/`max`; nomes não resolvidos; `m[k]` igual para mapeamentos e `bytesM`).
   - `coq/Elab.v`: a relação `elab_e`, que tipa cada expressão concreta com um tipo `θ`
     (literal ou não) e produz ao mesmo tempo a expressão anotada. As funções auxiliares
     (`mob`, `convi`, `ct`, `coerce`, `elab_bin`, ...) são as funções parciais da
     especificação. `elab_s` elabora comandos, e `elaborate` é a função extraída.
   - As regras de comandos da forma concreta diferem das anotadas só por `θ ⊳ π` no lugar de
     tipos idênticos. Por isso a tipagem da forma concreta é definida como "o programa se
     elabora, e a elaboração é bem tipada pelas regras de `Typing.v`" (`concrete_wt`), em vez
     de transcrever outra vez as regras S-* e F-*.
   - A elaboração de um contrato consulta o seu *cabeçalho* (`header`): variáveis sem
     inicializador e funções com corpo vazio. O contrato elaborado tem as mesmas assinaturas.

2. **Teoremas obrigatórios novos**, sem `Admitted` e sem axiomas:
   - `elab_sound`: se `elaborate p` devolve `p'`, então `p'` é a elaboração de `p` pela
     relação e `typecheck p' = true`.
   - `elab_complete`: se `p'` é a elaboração de `p` e é bem tipado, `elaborate p = Some p'`.
     Com o anterior, `elaborate_iff`: a elaboração aceita exatamente os programas de
     `concrete_wt`.
   - `elab_exp_typed`: cada expressão elaborada tem, pelas regras da forma anotada, exatamente
     o tipo e a mutabilidade que `elab_e` dá a ela. É o que garante que as anotações (tipo
     comum, conversões inseridas, tipo dos literais) são consistentes com a tipagem anotada.
   - `lit_fold_spec` (fidelidade): o cálculo eficiente das expressões literais coincide com as
     fórmulas da especificação (`**`, `<<` e `>>` não calculam potências enormes).

   O `elab_erase` previsto antes (apagar as anotações devolve o programa) é falso: a
   elaboração calcula as expressões literais (`2**256 - 1` vira um literal), transforma
   `address(0)` e `type(uint8).max` em literais e não distingue, na forma anotada, uma
   conversão explícita de uma implícita. Ele foi trocado por `elab_exp_typed` e pela relação
   `elab_e`, que diz construtor por construtor qual forma anotada cada forma concreta produz.

3. **Momento.** A elaboração foi o segundo incremento da F3b e cobre o fragmento já
   formalizado (M1 e tipos valor). Cada incremento seguinte estende `Surface.v`, `Elab.v` e as
   provas junto com o resto.

4. **Uso.** A F5 e a F7 produzem a forma concreta e chamam a elaboração extraída.
   - `SolPbt.Core.Build` passou a construir a forma concreta, e os exemplos de
     `SolPbt.Core.Examples` são escritos nela e elaborados (`elaborated`).
   - `SolPbt.Core.World.newWorldFromSource` elabora e cria o mundo, e aponta as declarações
     que não se elaboram.
   - A forma anotada escrita à mão (`SolPbt.Core.Build.Annotated`) fica só nos testes: a
     elaboração de cada exemplo precisa reproduzir exatamente a forma anotada que os testes do
     EVM confirmaram antes.

5. **Fatos do solc conferidos no caminho**, com casos no corpus e a especificação corrigida:
   - comparações entre literais não são calculadas: seguem o tipo comum dos tipos móveis
     (`1 == 1` é aceito, `-1 < 300` e `2**300 > 1` não);
   - em `**`, `<<` e `>>`, uma base literal precisa caber em `uint256`/`int256`, e um
     expoente literal precisa ter tipo móvel;
   - `b.length` de `bytesM` avalia `b`, com os efeitos e reverts
     (`test_bytesLengthEvaluatesOperand`). Por isso a forma anotada ainda não tem
     `b.length`: substituí-lo pelo literal `M`, como dizia o ADR 0009, só é correto quando `b`
     não tem efeitos nem pode reverter. Fica para um incremento posterior.

## Consequências

- A base de confiança perde a elaboração: do programa concreto até a execução, tudo passa por
  código extraído com prova.
- Cada incremento da F3b fica maior: além da semântica e da tipagem, estende a elaboração e
  as suas provas.
- Não houve propriedade QuickChick nova: as conjecturas (`elab_exp_typed`, `lit_fold_spec`)
  foram provadas diretamente, e a fidelidade das anotações é conferida pelos testes Haskell
  contra as formas anotadas confirmadas no EVM e por casos de elaboração (tipo comum com
  literal, literais grandes, conversões de literais, modo em `unchecked`).
- O benchmark do checkpoint segue na mesma ordem (cerca de 186 mil tx/s): a elaboração roda
  uma vez, antes de criar o mundo.
