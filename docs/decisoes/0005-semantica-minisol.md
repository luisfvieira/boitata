# ADR 0005 — Semântica do MiniSol (F2): modelo e base de fatos executável

- **Status:** aceita (F2, 2026-11-22)
- **Refina:** decisão D10 (semântica relacional + funcional) e seção 3 do PLANO

## Contexto

A F2 escreve em papel a semântica que a F3 formaliza em Rocq. Vários detalhes de execução do
Solidity não estão na documentação, ou estão de forma ambígua. Por exemplo:

- o que acontece com um ponteiro de storage para um elemento removido por `pop`;
- se `push()` zera a nova posição;
- se `try` captura uma chamada a um endereço sem código, uma falha por saldo insuficiente ou
  uma falha de decodificação do retorno;
- o que um getter devolve para um índice fora dos limites.

Errar nesses pontos tornaria o interpretador provado infiel ao EVM, e o teste diferencial
(F9) só descobriria isso muito depois.

## Decisão

1. **Semântica operacional de passos grandes** sobre o programa *anotado* pela tipagem:
   conversões explícitas, literais calculados, modo checked/wrapping em cada operação e locais
   de modificadores renomeados. Onde o Solidity não fixa a ordem, as regras avaliam da
   esquerda para a direita (a ordem que o via-IR procura seguir), com o lado direito da
   atribuição antes do alvo.
2. **Storage como árvore de valores.** Arrays dinâmicos são `(comprimento, mapa de
   elementos)`, e o mapa pode guardar posições além do comprimento. Ponteiros de storage são
   *caminhos* cujos índices são verificados na criação. Isso reproduz o EVM: `pop` zera o
   elemento, `push()` não zera, encolher por atribuição zera o excedente, e `delete` preserva
   o conteúdo de mapeamentos.
3. **Memória como heap** com alocação determinística (necessária ao teorema de determinismo)
   e referências compartilhadas. Na fronteira das chamadas externas, nos eventos e nos dados
   de revert, os valores passam a ser *valores profundos*, sem referências.
4. **ABI abstrata.** O despacho é por assinatura canônica. Os retornos são validados com
   `enc`/`dec` de palavras, e o conteúdo de tipos referência componente a componente. Dados
   de revert abstratos: `∅ | Error | Panic | Custom`.
5. **Atomicidade na chamada de mensagem** (inclusive a transferência de valor e os eventos) e
   na transação. O modo estático (`STATICCALL`) é decidido pela mutabilidade no tipo do
   *chamador*.
6. **Base de fatos executável.** Cada comportamento de execução usado pela especificação é um
   teste Foundry em `tests/semantica/`, rodado no CI com os dois geradores
   (`run-both.sh`). A especificação cita os testes pelo nome, e `scripts/check-corpus.py`
   verifica que todo teste citado existe. Os exemplos derivados à mão têm seus resultados
   finais confirmados pelo mesmo mecanismo (`Examples.t.sol`).
7. **Nova restrição estática `R-STRUCT-ARRAY-COPY`.** Durante a F2 descobriu-se que o gerador
   legado não implementa a cópia de memory para storage de arrays de structs; só o via-IR a
   implementa. Pelo princípio P1, o MiniSol rejeita essa cópia. O corpus ganhou o cabeçalho
   `solc: legacy-error` para registrar esses casos.

## Consequências

- A F3 transcreve as regras para `coq/Semantics.v`. Os teoremas obrigatórios estão enunciados
  na seção "Fidelidade e teoremas" da especificação.
- Aproximações conhecidas (gás, profundidade de chamadas, ABI de tipos referência com formas
  diferentes, motivo do revert com várias falhas, pré-compilados) estão listadas na mesma seção.
  O motor PBT e o teste diferencial devem evitá-las.
- Ao atualizar o solc, rode `scripts/check-corpus.py` e `tests/semantica/run-both.sh`. Se algum
  teste mudar, a semântica precisa ser revista.
