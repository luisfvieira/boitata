# ADR 0039 — Geração guiada por novidade: experimento sem ganho

- **Status:** aceita (2026-12-27): não adotar; o código do protótipo não entrou no repositório
- **Refina:** ADR 0023 (motor PBT)

## Contexto

O relatório aponta a geração guiada por cobertura como trabalho futuro: o Foundry, que a usa,
precisa de menos chamadas em vários defeitos de vários passos (ADR 0029). O interpretador extraído
não informa que comandos ou ramos executaram. Antes de instrumentar o Rocq, testamos um sinal
calculado só no Haskell.

## O que foi testado

- **Sinal.** Um passo tem como características a função com a classe do resultado, o par de funções
  em passos seguidos e, depois de um sucesso, um resumo de cada variável de estado dos alvos: a
  faixa do maior valor e quantos valores não nulos há (até 4), inclusive em mapeamentos aninhados
  e de structs. Uma versão anterior olhava só as variáveis escalares.
- **Corpus.** Uma sequência com uma característica nova é guardada, cortada no último passo que
  trouxe novidade (até 256 sequências; as curtas são sorteadas mais).
- **Mutação.** Um percentual das sequências começa por uma do corpus, alterada (cortar, trocar,
  inserir ou tirar um passo, trocar o remetente, emendar duas), e continua com passos novos. O
  tamanho é sorteado como o de uma sequência nova, então o orçamento em passos é o mesmo.

## Medição

14 variantes com defeito dos estudos de caso, sementes 101 a 140, 10 000 sequências (cerca de 116
mil passos). Mediana de passos até a detecção; uma semente sem detecção conta como o orçamento
inteiro.

| | Atual | 25% guiado | 50% guiado | 50%, só escalares |
|---|---|---|---|---|
| Detecções (de 560) | 555 | 553 | 551 | 553 |
| Razão das médias de passos (geométrica) | 1 | 1,10 | 1,20 | 1,19 |
| `BlackJackNoAccessControl` | 35 308 | 28 838 | 21 976 | 25 000 |
| `BlackJackReentrant` | 24 949 | 25 900 | 23 036 | 23 077 |
| `VaultOpenRedeem` | 23 355 | 29 561 | 30 511 | 28 247 |
| `VaultWithdrawRoundsDown` | 11 699 | 14 586 | 14 278 | 14 286 |
| `TokenInfiniteAllowance` | 47 412 | 53 318 | 57 526 | 53 318 |
| `TokenUnchecked` | 6 778 | 6 398 | 7 352 | 7 514 |
| `BankReentrant` | 4 188 | 4 774 | 4 567 | 3 234 |
| `BlackJackUnchecked` | 503 | 1 215 | 1 215 | 1 199 |

Nenhuma diferença é significativa com a correção para 14 comparações (Mann-Whitney, p < 0,0036). A
tendência é de piora nos defeitos rasos (`BlackJackUnchecked`, p = 0,007 e 0,008) e de melhora só no
`BlackJackNoAccessControl` (p = 0,016 com 50%). A guia custa de 22% a 57% mais tempo de CPU por
campanha (uma medição por estudo, nas versões corretas).

O corpus chega ao limite de 256 sequências antes da milésima sequência nos quatro estudos, com cerca
de 3 passos em média, e novas características continuam a aparecer (de 580 no Bank a 5 041 no
ERC4626, no fim, com a semente 1). O sinal não satura: ele aceita quase tudo, e a novidade não
indica proximidade de um defeito. Essa leitura é uma interpretação; não foi testada à parte.

## Decisão

1. Não adotar a guia por novidade. O motor continua a gerar cada sequência do zero.
2. O resultado não diz nada sobre a cobertura real de ramos, que exige instrumentar o interpretador
   no Rocq. Ela continua como trabalho futuro, com ganho incerto.
3. Uma nova tentativa usa o mesmo protocolo: orçamento igual em passos, pelo menos 40 sementes e
   correção para comparações múltiplas. Com 8 sementes, as medianas variaram mais que os efeitos
   medidos aqui.
