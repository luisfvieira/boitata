# ADR 0006 — Formalização em Rocq (F3) no fragmento do marco M1

- **Status:** aceita (F3, 2026-11-22)
- **Refina:** decisões D9–D12, seção 3 e marco M1 do PLANO; ADR 0002 (extração)

## Contexto

A F3 transcreve para Rocq a especificação das F1 e F2: sintaxe, tipagem, type checker,
semântica relacional, interpretador com fuel e os cinco teoremas obrigatórios. O plano manda
fazer antes o marco M1 (CLAUDE.md: "siga a ordem das fases e o marco M1 antes de ampliar o
escopo"). O M1 é uma fatia vertical, com `uint256`, `mapping`, `require`, funções e uma
transação, levada até a extração e um PBT simples sobre o MyToken. O checkpoint de desempenho
vem no fim do M1. Formalizar o MiniSol inteiro antes disso inverteria a ordem e atrasaria o
checkpoint que decide entre as arquiteturas A e B.

## Decisão

1. **A F3 é entregue em dois incrementos.** O primeiro, este, cobre o fragmento M1 com os
   cinco teoremas provados. O segundo (F3b) estende as mesmas definições ao MiniSol completo
   depois do checkpoint do M1, na ordem: larguras e conversões de inteiros; arrays, structs e
   memória (heap); eventos e erros customizados; `constant`/`immutable`; modificadores; ether
   e `payable`; chamadas externas, `try`/`catch` e chamadas de baixo nível.

2. **Fragmento M1.**
   - Tipos: `bool`, `uintN`, `address` e `mapping` (aninhado).
   - Expressões: literais, locais, variáveis de estado, `msg.sender`, `block.timestamp`,
     `block.number` e `block.prevrandao`, `!`, aritmética checked/unchecked
     (`+ - * / %`), comparações, `&&`/`||` com curto-circuito, indexação de mapeamentos e
     chamadas internas.
   - Comandos: declaração, atribuição, chamada, bloco, `unchecked`, `if`, `while`, `break`,
     `continue`, `return`, `require`/`revert` com mensagem literal e `assert`.
   - Declarações: funções com visibilidade e mutabilidade (sem `payable`), construtor,
     inicializadores, getters.
   - Transações: chamada e implantação.

   O que fica de fora o type checker rejeita, porque a sintaxe Rocq simplesmente não tem esses
   construtores. `examples/MyTokenM1.sol` é o MyToken reescrito nesse fragmento.

3. **A sintaxe Rocq é a forma anotada da especificação**, com literais com tipo, operações com
   tipo e modo (`Chk`/`Wrap`) e nomes resolvidos. Como as conversões implícitas já vêm
   explícitas, as regras exigem tipos idênticos onde a especificação usa `⇝`. A elaboração da
   forma concreta para a anotada (tipo dos literais, tipo comum, inserção de conversões) fica
   para o parser e a EDSL (F5/F7). **Pendente para a F3b:** decidir se essa elaboração também
   deve ser escrita e provada em Rocq.

4. **Escolhas de transcrição** (equivalentes às regras em papel para programas bem tipados):
   - `carrega` decide entre ler o valor e devolver o caminho pela forma da árvore de storage
     (folha ou mapeamento), e não pelo tipo anotado.
   - S-Bloco usa `SMap.restrict` (`ρ'|dom(ρ)`). O corpo de funções e construtores é uma lista
     de comandos, executada como bloco.
   - O esquema de propagação de revert vira regras explícitas, uma por premissa que pode
     reverter. `require` e `assert` têm uma regra para condição verdadeira e outra para
     condição falsa.
   - Corpos de `if`/`while` não podem ser declarações. O solc exige um bloco; o caso
     `tests/minisol/type/decl-as-branch.sol` registra isso, que a gramática da F1 não excluía.

5. **Teoremas** (todos sem `Admitted` e sem axiomas; `Print Assumptions` mostra "Closed under
   the global context"):
   - T1 (`Soundness.v`): `interp fuel cfg = Ok r -> cfg ⇓ r`, das expressões às transações.
   - T2 (`Completeness.v`): determinismo de todos os juízos. Sai como corolário da completude,
     que o PLANO lista como desejável e também está provada, na forma forte: o resultado vale
     para todo fuel a partir de um certo `n`.
   - T3 (`TypeSafety.v`): para programa bem tipado e estado bem formado, o interpretador nunca
     dá `Stuck`, e o estado final continua bem formado.
   - T4 (`Typecheck.v`): `typecheck P = true <-> wt_program P`.
   - T5 (`Properties.v`): uma transação revertida ou inválida deixa o estado intacto.
   - Também provado: aritmética checked nunca dá wrap (`Values.checked_no_wrap`).

6. **Mapas e extração.**
   - Os mapas finitos (`Maps.v`) são listas de associação em Rocq e são realizados com
     `Data.Map.Strict` (chaves `Integer` e `String`) em `ExtrSolPbt.v`.
   - Disciplina obrigatória: o código só acessa um mapa por `empty`, `get`, `set` e `restrict`,
     que têm a mesma semântica observável nas duas representações.
   - Também passam a ser realizados `Z.quot` e `Z.rem`, e `nat` vira `Integer` (o fuel).
   - A extração do Rocq não gera `import`s, por isso o `coq/Makefile` acrescenta
     `import qualified Data.Map.Strict` (e `Data.Bits`/`Data.Char`, usados pelo
     `ExtrHaskellString`) ao arquivo extraído. É a única alteração feita nele, automática e
     idempotente.
   - O código extraído não usa `unsafeCoerce`.

7. **QuickChick** (`coq/qc/SemanticsQC.v`): um gerador dirigido pelos tipos produz contratos
   do fragmento. Os testes cobrem T3 em 10 mil programas aceitos, a monotonicidade do fuel
   (conjectura ainda sem prova) e a aritmética checked.

## Consequências

- O interpretador extraído roda o MyTokenM1 de ponta a ponta: são 26 testes em
  `hs/solpbt-core/test`, inclusive o invariante "soma dos saldos = totalSupply" sobre sequências
  aleatórias. Uma medição informal deu cerca de 250 mil transferências/s, muito acima do limite
  proposto no ADR 0003. A medição oficial é a do checkpoint do M1.
- A F4 constrói a API de execução sobre `SolPbt.Core.Interp`, que por enquanto só reexporta o
  que foi extraído. O módulo `SolPbt.Core.Hello` e o `coq/Hello.v` da F0 foram removidos.
- A F3b vai estender cada juízo com novos construtores. As provas foram escritas com
  automação por casos (`crush`, `comp_tac`, `fin`) para facilitar isso. Duas mudanças de
  estrutura são esperadas: o heap no estado mutável e a continuação Ψ com modificadores no
  juízo de comandos.
