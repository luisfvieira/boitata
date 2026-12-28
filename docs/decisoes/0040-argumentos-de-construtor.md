# ADR 0040 — Argumentos de construtor variados entre as sequências

- **Status:** aceita (2026-12-27)
- **Refina:** ADR 0025 (convenção de implantação), ADR 0023 (motor PBT)

## Contexto

Pela convenção da CLI, um parâmetro de construtor sem configuração recebe um valor gerado da
semente. Esse valor era sorteado uma vez por campanha: um defeito que só aparece com certos
argumentos escapava de todas as sequências quando o sorteio não ajudava. O ADR 0025 deixou a
variação para depois.

## Decisão

1. **Uma implantação por sequência.** Uma campanha com argumentos gerados refaz o roteiro com
   argumentos novos a cada sequência (`campaignVariants`, em `SolPbt.PBT`; `dcVaryArgs`, em
   `SolPbt.PBT.Deploy`). A primeira sequência usa a implantação de base, a que `solpbt test -v`
   mostra numa campanha que passa. Se nenhuma das tentativas de uma sequência implanta, ela usa a de
   base também.
2. **O que não muda.** Os argumentos configurados ficam fixos. Os contratos são os mesmos, nos
   mesmos endereços, então os alvos, os rótulos e os passos valem em qualquer implantação. O
   programa não é elaborado de novo a cada sequência (`runSetupFrom`). Os argumentos dependem da
   semente e do número da sequência, não do gerador dos passos: sem argumentos gerados, a mesma
   semente dá a mesma campanha de antes.
3. **Estado inicial.** Os invariantes são conferidos também na implantação de cada sequência. Uma
   violação ali é um contraexemplo sem passos.
4. **Redução.** Depois dos passos, os argumentos gerados são reduzidos com `shrinkValue`, enquanto a
   falha for a mesma, e os passos são reduzidos de novo com eles, até nada mudar. Cada rodada testa
   a falha em até 1 000 implantações (ou `shrink-budget`, se for menor); as que revertem são
   descartadas e não contam. O contraexemplo guarda a implantação com que falha (`cxSetup`), e o
   relatório e o teste Foundry exportado usam essa.
5. **Desligar.** `vary-args = false`, em `[test]`, volta a uma implantação por campanha. Quando o
   contrato só aceita argumentos coerentes entre si, o melhor é configurá-los.

## Medição

- `tests/pbt/Commission.sol` é um contrato novo, em que só uma taxa acima de 100% quebra o
  invariante. Com 500 sequências, o defeito é achado em 100 de 100 sementes; com `vary-args =
  false`, em 21. As 100 dão o mesmo contraexemplo mínimo, `fee = 20000` e `trade(1)`.
- Os exemplos passam nas sementes 1 a 100, sem falha nem erro.
- Em cinco exemplos com argumentos gerados, a CPU por campanha sobe de 7% a 27% (uma medição de cada).
- Os estudos de caso, `tests/pbt` (fora o caso novo) e o tutorial configuram todos os argumentos: as
  saídas são as mesmas, e os resultados da F11c (ADR 0029) continuam valendo.

## Consequências

- Uma propriedade precisa valer para quaisquer argumentos que o construtor aceite. Se ela supõe uma
  faixa, o construtor precisa exigi-la, ou a configuração, fixar o valor.
- O harness da F11c refaz a implantação da campanha. Um estudo novo com argumentos gerados precisa
  configurá-los (ou usar `vary-args = false`) para que as ferramentas testem o mesmo contrato.
