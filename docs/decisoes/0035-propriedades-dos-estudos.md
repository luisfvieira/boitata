# ADR 0035 — Propriedades mais fortes nos estudos de caso

- **Status:** aceita (2026-12-07)
- **Revê:** a decisão "propriedades dos estudos (revisável)" do ADR 0029
- **Refina:** ADR 0028 (estudos de caso)

## Contexto

Nos experimentos da F11c (`experiments/RESULTADOS.md`), o solpbt achou o `BankReentrant` e o
`BlackJackUnchecked` em 8 de 10 sementes cada. Uma análise das falhas mostrou que nenhuma das duas
é um ponto cego do motor: as sementes perdidas acham o defeito com 100 000 sequências (o
`BlackJackUnchecked` nas sequências 15 469 e 21 142; o `BankReentrant` nas 31 178 e 33 066), e, em
100 sementes novas com o orçamento dos estudos (10 000 sequências), o solpbt achou o
`BankReentrant` em 89 e o `BlackJackUnchecked` em 95. O defeito é raro porque a invariante só vê o
último sintoma dele:

- **`BlackJackUnchecked`.** `join` aceita uma aposta que a banca cobre, mas não o natural, que
  paga 3:2; `settle` subtrai em `unchecked`. `invariant_solvent` só quebra quando a subtração dá a
  volta, e isso pede, num `round`, a aposta entre 41% e 50% do valor (cerca de 7% dos `pct`
  gerados), a revelação (50%) e um natural do jogador sem natural da banca (8/169 · 161/169, cerca
  de 4,5%): cerca de uma chamada de `round` em 700, numa campanha com cerca de 50 funções.
- **`BankReentrant`.** `invariant_solvent` não soma o saldo do atacante gerado, que o contrato de
  teste não conhece, e só quebra quando o atacante leva mais do que depositou. Com depósito `X`,
  reentrada `a'` e saque `a`, isso pede `X < a + a' ≤ X + depósitos alheios + taxas`.

## Decisão

1. **BlackJack.** `IBlackJack` e as cinco implementações ganham `stake(id)`, a aposta da mesa, e o
   `BlackJackTest` ganha `invariant_covered`: em cada mesa, o bankroll (`escrow(id) - stake(id)`)
   cobre o natural além da aposta (`bankroll ≥ aposta + aposta / 2`). É a garantia que a versão
   correta de `join` dá e que `settle` supõe, e a invariante quebra quando uma aposta sem cobertura
   é aceita, sem esperar o natural. Numa mesa em que sai o natural na própria rodada, a mesa é
   encerrada na mesma transação (a aposta volta a zero) e quem quebra é `invariant_solvent`, como
   antes.
2. **Bank.** `IBank` e as quatro implementações ganham a lista de quem já depositou
   (`holders(i)`, `holderCount()`, com `isHolder` para não repetir), e `invariant_solvent` soma o
   saldo de todos eles, não só dos três atores e do contrato de teste. Assim a invariante vê o
   atacante gerado, que o teste não conhece, e quebra no primeiro saldo que fica maior que o ether
   que o sustenta, sem esperar o atacante levar mais do que depositou. Saem as constantes `A1`–`A3`
   do `BankTest`.

   O endereço do atacante não entra no teste como constante. No solpbt ele é sempre
   `0xc0000002` (o terceiro contrato implantado), mas o harness das outras ferramentas
   (ADR 0029) implanta com `new` a partir do primeiro ator, e o atacante fica em outro endereço:
   uma constante daria a invariante mais forte só ao solpbt. A lista vale do mesmo jeito nas quatro
   ferramentas.
3. **Experimentos.** Os experimentos da F11c rodam de novo uma vez só, depois do BlackJack e do
   Bank, com o cofre ERC-4626 do ADR 0036 (o roteiro do ADR 0029, seção "Como rever"). Os números
   de `experiments/RESULTADOS.md`, do ADR 0029, do relatório e dos READMEs passam a ser os dessa
   rodada.

## Verificação

### BlackJack

- 100 sementes (11 a 110) com o orçamento dos estudos e a configuração de detecção dos
  experimentos (`candidates = 1`, `shrink-budget = 0`), arquivo antigo × novo:

  | Campanha | Antes | Depois |
  |---|---|---|
  | `BlackJack` (correta) | 0/100 falhas | 0/100 falhas |
  | `BlackJackUnchecked` | 95/100; mediana 3 684 | 100/100; mediana 592 |
  | `BlackJackBlockRandom` | 100/100; mediana 97 | 100/100; mediana 82 |
  | `BlackJackReentrant` | 86/100; mediana 5 808 | 86/100; mediana 5 142 |
  | `BlackJackNoAccessControl` | 100/100; mediana 4 324 | 100/100; mediana 3 972 |

  "Mediana" é a da sequência que achou a falha. A função `stake` muda o conjunto de funções
  chamadas e, com ele, as sequências de cada semente, então as outras variantes mudam por acaso,
  sem tendência. Nas sementes 1 a 10, o `BlackJackUnchecked` falha em todas, em 9 por
  `invariant_covered`.
- O golden `case-studies/expected.txt` mudou só no BlackJack. Com a semente 10, a primeira aposta
  sem cobertura teve um natural, então o contraexemplo do `BlackJackUnchecked` continua sendo de
  `invariant_solvent` (sequência 1 141, antes 6 944).
- `scripts/check-corpus.py` e `scripts/check-pbt-export.py --root case-studies` (11 contraexemplos
  no EVM, legado e via-IR) passam.

### Bank

- As mesmas 100 sementes e a mesma configuração, arquivo antigo × novo:

  | Campanha | Antes | Depois |
  |---|---|---|
  | `Bank` (correta) | 0/100 falhas | 0/100 falhas |
  | `BankReentrant` | 89/100; mediana 5 251 | 100/100; mediana 1 724 |
  | `BankUnchecked` | 100/100; mediana 561 | 100/100; mediana 545 |
  | `BankOpenFees` | 100/100; mediana 11 | 100/100; mediana 12,5 |
- O golden `case-studies/expected.txt` mudou só no Bank. Com a semente 10, o contraexemplo do
  `BankReentrant` tem 3 passos (sequência 1 107, antes 4 passos na 7 658): o atacante se arma para
  reentrar com `withdraw(1)`, deposita 1 wei e saca 0; na reentrada ele leva o 1 wei, e o saque de
  fora grava o saldo antigo de volta.
- `scripts/check-corpus.py` (306 casos e os exemplos) e `scripts/check-pbt-export.py --root
  case-studies` (14 contraexemplos no EVM, legado e via-IR, com o ERC-4626 do ADR 0036) passam.

### Experimentos

A rodada de 2026-12-07 (`experiments/RESULTADOS.md`, ADR 0029) comparada com a de 2026-12-05,
nas variantes dos três estudos antigos (10 sementes cada):

| Campanha | solpbt | Medusa | Echidna | Foundry |
|---|---|---|---|---|
| `BankReentrant` | 8 → 10 | 4 → 10 | 8 → 10 | 5 → 10 |
| `BlackJackUnchecked` | 8 → 10 | 10 → 10 | 9 → 10 | 0 → 10 |
| Total das 11 variantes | 106 → 109 | 103 → 107 | 95 → 97 | 92 → 103 |

- As duas variantes passaram a ser achadas em todas as sementes nas quatro ferramentas. O Foundry,
  que não achava o `BlackJackUnchecked` em nenhuma, foi o que mais ganhou. No `BankReentrant`, o
  contraexemplo do Foundry caiu de 8 para 3 passos, como nas outras.
- As outras células mudaram por acaso: as funções novas (`stake`, `holders`, `holderCount`)
  mudam as sequências de cada semente. A maior mudança foi o Foundry no `BlackJackReentrant`, de
  9 para 5 de 10.
- Nos mutantes, `invariant_covered` matou nas quatro ferramentas o `join` com `||` trocado por
  `&&` (m0037) e o `escrow` que subtrai a aposta; o `join` que cobre só
  `msg.value - 2` além da aposta morreu só no Medusa. Um `reveal` com a fase negada, que só o
  Echidna matava, ficou vivo nas quatro. O Bank tem 56 mutantes (antes 52), e os dois da lista
  de depositantes que a encurtam (sem o `push`, ou com a conferência de `isHolder` negada)
  sobrevivem: uma lista menor só enfraquece a soma.

## Consequências

- O `BlackJackReentrant`, achado em 86 de 100 sementes (9 de 10 na rodada dos experimentos), é o
  próximo candidato a uma propriedade mais direta.
- O Bank ganhou código (a lista de depositantes), e com ele mutantes novos; a contagem de mutantes
  não se compara número a número com a das rodadas anteriores.
