# ADR 0010 — Elaboração da forma concreta para a anotada em Rocq

- **Status:** aceita (F3b, 2026-11-24)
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
   - `coq/Surface.v`: a sintaxe concreta abstrata do MiniSol (literais sem tipo, operadores
     sem tipo nem modo, `type(T).min`/`max` e `.length` como construções, nomes não
     resolvidos).
   - `coq/Elab.v`: `elaborate`, simplesmente tipada, que devolve o programa anotado ou um
     erro com a regra violada.
   - A tipagem da forma concreta (as regras da especificação com `⇝`) é transcrita como
     relação indutiva.

2. **Teoremas obrigatórios novos**, sem `Admitted` na branch principal:
   - `elab_sound`: se `elaborate p` devolve `p'`, então `typecheck p' = true` (e, por
     `typecheck_correct`, `p'` é bem tipado).
   - `elab_complete`: se `p` é bem tipado pelas regras da forma concreta, `elaborate p`
     tem sucesso.
   - `elab_erase`: apagar as anotações de `p'` devolve `p`. A elaboração só acrescenta
     informação; não muda o programa.

3. **Momento.** A elaboração entra como o próximo incremento da F3b, cobrindo o fragmento já
   formalizado (M1 e tipos valor). Cada incremento seguinte estende `Surface.v`, `Elab.v` e as
   três provas junto com o resto. Assim, se a forma anotada não tiver informação suficiente
   para a elaboração, isso aparece agora, e não depois de arrays, structs e chamadas
   externas.

4. **Uso.** A F5 e a F7 produzem a forma concreta e chamam a elaboração extraída. Os
   exemplos Haskell passam a ser escritos na forma concreta, e a forma anotada escrita à mão
   fica só nos testes da própria elaboração.

## Consequências

- A base de confiança perde a elaboração: do texto do programa (depois do parser) até a
  execução, tudo passa por código extraído com prova.
- Cada incremento da F3b fica maior: além da semântica e da tipagem, estende a elaboração
  e as suas provas.
- O QuickChick ganha uma propriedade: os programas concretos gerados que a elaboração aceita
  passam no type checker, e apagar as anotações devolve o programa gerado.
