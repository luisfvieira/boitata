# ADR 0035 — Propriedades mais fortes nos estudos de caso

- **Status:** em andamento (2026-12-06): BlackJack feito; Bank e a nova rodada dos experimentos
  pendentes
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
2. **Bank.** Pendente.
3. **Experimentos.** A nova rodada fica para depois do Bank, para refazer os experimentos uma vez
   só (o roteiro do ADR 0029, seção "Como rever"). Até lá, os números de `experiments/RESULTADOS.md`,
   do ADR 0029, do relatório e dos READMEs são os das propriedades antigas.

## Verificação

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

## Consequências

- O `BlackJackReentrant`, achado em 86 de 100 sementes, é o próximo candidato a uma propriedade
  mais direta.
- Entre os mutantes de `join` vivos nas quatro ferramentas no ADR 0029, os que aceitam apostas sem
  cobertura (como o m0037, `||` por `&&`) devem morrer com `invariant_covered`; a nova rodada dos
  experimentos vai medir isso.
