# ADR 0029 — F11c: mutantes e comparação com Echidna, Medusa e Foundry

- **Status:** aceita (F11c, 2026-11-30)
- **Refina:** F11 do plano, ADR 0023 (motor PBT), ADR 0025 (CLI), ADR 0028 (estudos de caso)

## Contexto

A F11c fecha a F11 (ADR 0026) com o critério do plano: uma tabela de mutantes mortos, tempo até a
falha e tamanho do contraexemplo, comparando o solpbt com Echidna, Foundry e Medusa nos estudos de
caso da F11b. Por decisão do usuário:

- os mutantes vêm de um mutador próprio, sobre a forma concreta, e não de uma ferramenta externa
  (Gambit);
- as outras ferramentas rodam um harness gerado da campanha do solpbt, e não harnesses escritos à
  mão;
- todas as ferramentas recebem o mesmo número de chamadas.

O contrato de teste dos estudos recebe os alvos pelo construtor (o MiniSol não cria contratos a
partir de contratos), e Echidna, Medusa e Foundry implantam um contrato sem argumentos (ou um
`setUp`).

## Decisão

1. **Pacote `hs/solpbt-experiments`** (biblioteca, executável `solpbt-exp` e testes) e o driver
   `experiments/run.py`. `solpbt-exp campaigns` e `solpbt-exp mutants` escrevem um diretório por
   campanha ou mutante (`experiments/work/`, fora do git). O driver roda as quatro ferramentas,
   grava uma linha por execução em `experiments/results/*.csv` (uma execução interrompida
   continua de onde parou) e escreve `experiments/RESULTADOS.md`. Os experimentos não rodam no CI
   (ferramentas externas e horas de execução); o CI compila o pacote e roda os testes dele.
   `scripts/setup-toolchain.sh experiments` instala as ferramentas.

2. **Mutador** (`SolPbt.Experiments.Mutate`). Os operadores agem na forma concreta
   (`coq/Surface.v`), um por mutante, só no contrato escolhido:

   | Operador | Mutação |
   |---|---|
   | AOR | troca `+ - * / %` entre si, também em `op=` |
   | ROR | troca `< <= > >= == !=` entre si |
   | LOR | troca `&&` e `\|\|` |
   | UOD | remove uma negação |
   | NEG | nega a condição de um `if` ou de um `require` |
   | SDL | apaga um comando (atribuição, `op=`, chamada, `require`, `revert`, `delete`, `push`, `pop`, chamada externa ou de baixo nível) |
   | LIT | troca um literal inteiro por 0 e pelo sucessor, e um booleano pela negação |

   `emit` não é apagado, porque nenhuma propriedade observa eventos. Os mutantes que a elaboração
   extraída rejeita e os que se imprimem igual ao original ou a outro mutante são descartados. Um
   mutante cuja implantação falha seria natimorto e ficaria fora da contagem; nenhum o foi. Os
   mutantes saem da campanha da versão correta: Bank (52), Token (76) e BlackJack (416, dos quais
   100 sorteados com a semente 1).

3. **Programa da campanha.** Cada diretório tem o programa da campanha impresso pelo
   pretty-printer: as interfaces e os contratos implantados, então a CLI monta uma campanha só. O
   NatSpec não sobrevive à impressão, e os argumentos configurados (o `1000000` do `Token`) vão
   para o `solpbt.toml` do diretório. As quatro ferramentas leem o mesmo Solidity impresso.

4. **Harness** (`SolPbt.Experiments.Harness`). Um contrato `SolpbtHarness` (Solidity completo,
   fora do MiniSol) serve às três outras ferramentas:
   - o construtor refaz as implantações do roteiro da convenção (ADR 0025), na mesma ordem, com
     os mesmos argumentos e com `prank` do primeiro ator, inclusive o atacante gerado (ADR 0023).
     O `prank` vale para a criação de contratos no Echidna, no Medusa e no Foundry (conferido:
     o `owner` do `Bank` é o primeiro ator), então o `Token` cunha para ele e o `Bank` o tem como
     dono, como no solpbt;
   - para cada função que as sequências do solpbt chamam (as funções externas dos alvos, sem as
     `invariant_*`) e para cada envio de ether a um alvo com `receive`, o harness tem uma função
     que repassa a chamada com `prank` do remetente e o mesmo valor. As ferramentas sorteiam entre
     as mesmas funções que o solpbt;
   - um `Panic(0x01)` devolvido por um alvo fica registrado. As propriedades do harness
     (`invariant_*` devolvendo `bool`) repassam as `invariant_*` dos alvos e conferem que nenhum
     `assert` falhou. Echidna e Medusa as conferem no modo de propriedades. O modo de asserções
     do Echidna ignoraria as propriedades, e as verificações com `assert` dos testes precisam das
     duas. O Foundry as junta numa `invariant_solpbt`, porque cada função `invariant_*` é uma
     campanha à parte no Foundry.

   O atacante gerado entra nas quatro ferramentas, então os alvos são os mesmos. Sem ele, as
   outras ferramentas não teriam como reentrar.

5. **Orçamento e configuração.** O solpbt roda 10 000 sequências de até 30 passos (cerca de
   116 mil chamadas, o orçamento da F11b). As outras rodam 116 000 chamadas em sequências de 30:
   - Echidna `testLimit`/`seqLen`;
   - Medusa `testLimit`/`callSequenceLength`;
   - Foundry 3 867 execuções de profundidade 30.

   Os remetentes são os três atores do solpbt, com 100 ether cada. Cada ferramenta usa um worker,
   como o solpbt. O Echidna e o Medusa usam o Slither, como no uso normal: sem ele, o Echidna não
   achou o `BankUnchecked`, porque o Slither dá as constantes do código. O Medusa usa a cobertura
   (a 1.5.1 quebra com ela desligada). As demais opções ficam no padrão de cada ferramenta,
   inclusive os geradores, o shrinking e as mudanças do bloco. O Foundry não muda o bloco nas
   campanhas de invariantes. Nenhum defeito dos estudos depende do tempo.

6. **Métricas.** Para cada execução, o driver registra:
   - **Veredito:** falha achada ou não, dentro do orçamento.
   - **Tempo de fuzzing até a detecção,** sem a compilação e o Slither:
     - Echidna: os instantes do próprio log, de `Starting FuzzerAgent` a `falsified!`.
     - Medusa: a chegada das linhas da saída, de `Fuzzing with` a `Shrinking call sequence`.
     - Foundry: o `duration` do teste numa execução com `shrink_run_limit = 0`.
     - solpbt: o tempo do processo numa execução com `candidates = 1` e `shrink-budget = 0`.

     Numa campanha sem falha, o tempo é o da campanha inteira.
   - **Chamadas até a detecção,** onde a ferramenta as informa com exatidão: o solpbt (o
     contraexemplo ganhou o campo `cxCalls`, e a CLI o mostra: "sequência 44 após 210 passos") e
     o Foundry. O `Total calls` do Echidna inclui o shrinking, e o Medusa só informa as chamadas a
     cada 3 s.
   - **Tamanho do contraexemplo** depois do shrinking padrão de cada ferramenta. O solpbt e o
     Foundry rodam de novo com o shrinking. O Echidna 2.4 não para depois da falha mesmo com
     `stopOnFail`, então recebe SIGINT quando o shrinking termina e imprime o relatório. O Medusa
     para sozinho.

   O Medusa não aceita semente, então as dez execuções dele são independentes, sem reprodução
   exata. As versões: Echidna 2.4.0, Medusa 1.5.1, Foundry 1.10.0, crytic-compile 0.4.2,
   Slither 0.11.6 e solc 0.8.39. As execuções rodam quatro de cada vez num computador de 12
   núcleos.

## Resultados

A tabela completa está em `experiments/RESULTADOS.md` (14 campanhas com 10 sementes e 228
mutantes com uma semente, nas quatro ferramentas, 1 472 execuções). Os números abaixo são da
rodada de 2026-12-05, com a `v0.2.0` (todo o MiniSol no núcleo). A primeira rodada, de
2026-12-01, era da `v0.1.0`. Nas variantes, a segunda mudou duas células: o Medusa, que não
aceita semente, achou o `BankReentrant` em 4 de 10 (antes 5), e o Foundry achou o
`TokenInfiniteAllowance` em 8 de 10 (antes 9). Nos mutantes, mudaram três, cada um numa
ferramenta (um a mais para o Foundry, dois a menos para o Medusa). O solpbt e o Echidna deram
as mesmas detecções.

- **Detecção nas variantes** (11 variantes com 10 sementes, 110 campanhas):

  | Ferramenta | Achadas |
  |---|---|
  | solpbt | 106 |
  | Medusa | 103 |
  | Echidna | 95 |
  | Foundry | 92 |

  Nenhuma ferramenta acusou falha nas versões corretas. Onde cada uma falhou:
  - Echidna: não achou o `TokenInfiniteAllowance` em nenhuma semente.
  - Foundry: não achou o `BlackJackUnchecked` em nenhuma semente, e o `BankReentrant` em 5 de 10.
  - Medusa: achou o `BankReentrant` em 4 de 10.
  - solpbt: achou o `BankReentrant` e o `BlackJackUnchecked` em 8 de 10 cada.
- **Tempo.** O tempo de uma campanha correta inteira, com cerca de 116 mil chamadas, ficou:

  | Ferramenta | Tempo |
  |---|---|
  | solpbt | 2,0–5,0 s |
  | Foundry | 5,6–8,7 s |
  | Medusa | 33–78 s |
  | Echidna | 105–240 s |

  Todas rodaram com um worker. O interpretador extraído, com o Keccak extraído, é mais rápido
  que o EVM das outras ferramentas neste uso. Nas outras três, cada passo passa pelo harness
  (um `prank` e uma chamada a mais). Nas variantes, o solpbt chega à detecção em até 2,6 s
  (mediana), e o Echidna em até 49 s.
- **Chamadas até a detecção.** Só o solpbt e o Foundry as informam. O solpbt precisa de menos
  chamadas nos defeitos rasos, porque as sequências começam curtas:
  - `BlackJackBlockRandom`: 88 contra 1 131;
  - `TokenSelfTransfer`: 237 contra 1 500.

  O Foundry, guiado por cobertura, precisa de menos chamadas em alguns defeitos de vários passos:
  - `TokenUnchecked`: 1 346 contra 8 342;
  - `BlackJackNoAccessControl`: 9 152 contra 38 770;
  - `BlackJackReentrant`: 18 807 contra 39 092.
- **Tamanho do contraexemplo.** É quase sempre o mesmo nas quatro ferramentas (1 a 3 passos), com
  três exceções:
  - o Foundry deixa 8 passos no `BankReentrant`, onde as outras deixam 3;
  - no `BlackJackReentrant`, o Medusa deixa 4 e o Foundry 3, onde o solpbt e o Echidna deixam 2;
  - no `BlackJackUnchecked`, o Medusa deixa 2, onde o solpbt e o Echidna deixam 1.
- **Mutantes.** Dos 228, as ferramentas mataram 56 (25%) juntas:

  | Ferramenta | Mortos |
  |---|---|
  | solpbt | 54 |
  | Foundry | 54 |
  | Medusa | 53 |
  | Echidna | 47 |

  Só um mutante foi morto por uma ferramenta sozinha: o `reveal` do BlackJack com a fase negada
  (`BlackJack/m0074`), que só o Echidna matou, com 4 passos (na primeira rodada, o Medusa também
  o matou). Dos nove mortos que o Echidna perdeu, sete são do `Token`: cinco no `_spendAllowance`
  (o mesmo ponto cego do `TokenInfiniteAllowance`) e dois que trocam `-` por `/` no saldo
  (`_transfer` e `_burn`). O solpbt perdeu dois mutantes do BlackJack: esse
  `reveal` e um `join` sem a conferência da fase, que o Foundry e o Medusa mataram.

  Os 172 vivos mostram sobretudo o limite das propriedades dos estudos, não das ferramentas. Os
  contratos de teste conferem solvência, conservação, controle de acesso e imprevisibilidade, e
  não o comportamento funcional. Por exemplo:
  - um `deposit` que não credita o saldo mantém o banco solvente;
  - uma taxa diferente não quebra propriedade nenhuma;
  - um pagamento menor no BlackJack também não.

  A nota de mutação mede a força das propriedades tanto quanto a das ferramentas.

## Decisão sobre as propriedades dos estudos (revisável)

> Em revisão pelo [ADR 0035](0035-propriedades-dos-estudos.md) (BlackJack feito; Bank e a nova
> rodada dos experimentos pendentes). Os números deste ADR são os das propriedades antigas e dos
> três primeiros estudos; o [ADR 0036](0036-estudo-erc4626.md) acrescenta o cofre ERC-4626.

Os mutantes mostraram que as propriedades dos estudos de caso são fracas para medir mutação: 172 dos
228 mutantes sobrevivem às quatro ferramentas, e a maioria é equivalente em relação às propriedades,
não um defeito que as ferramentas deixaram passar. Por decisão do usuário (2026-12-01), a F11c
fecha com os contratos de teste da F11b como estão, e a limitação fica registrada aqui.

**Motivos.**
- O objetivo da F11c é comparar as ferramentas. Com as mesmas propriedades nas quatro, a
  comparação vale, e as diferenças de detecção (variantes) e de mortos (47 a 54) são das
  ferramentas.
- Fortalecer as propriedades muda os estudos da F11b (contratos de teste, golden
  `case-studies/expected.txt`, contraexemplos exportados) e exige rodar de novo todos os
  experimentos (cerca de 3 h).

**Como rever.** O caminho é acrescentar aos contratos de teste propriedades funcionais, que os
sobreviventes de `experiments/RESULTADOS.md` indicam:
- Bank: handlers no contrato de teste que depositam e sacam e conferem o efeito (um `deposit`
  credita exatamente `msg.value`; um saque reduz o saldo em `amount` e paga `amount - fee`, com a
  taxa de 1%). A invariante de solvência compara com "no máximo" porque o teste não conhece todos
  os titulares (o atacante gerado também deposita). Uma igualdade exige que o banco exponha a soma
  dos saldos, ou que o teste a acompanhe com uma variável fantasma nos próprios handlers.
- Token: handlers que conferem que `transfer` e `transferFrom` movem exatamente `value` entre os
  dois saldos e que `approve` grava a allowance. A conservação também usa "no máximo", pelo mesmo
  motivo.
- BlackJack: o pagamento de cada mão confere com as regras (natural paga 3:2, vitória 1:1,
  empate devolve a aposta, derrota perde); a mão da banca para em 17 ou mais; as cartas ficam
  entre 1 e 10.

Depois:
1. regenerar o golden dos estudos (`SOLPBT_ACCEPT=1 cabal test solpbt-cli`) e conferir que as
   versões corretas passam e as 11 variantes falham;
2. rodar `experiments/run.py prepare`, apagar `experiments/results/*.csv` e rodar `variants`,
   `mutants` e `report`;
3. atualizar a seção Resultados deste ADR e o parágrafo da F11c no PLANO.

Mutantes de fato equivalentes vão continuar vivos, como `tableCount /= 1` ou `% 13 * 1` contra
`% 13 + 1` quando o resultado não muda a propriedade. Para separá-los dos não equivalentes, é
preciso anotá-los à mão.

## Consequências

- `experiments/RESULTADOS.md` é a tabela do critério da F11, e os CSVs de `experiments/results/`
  guardam cada execução. `experiments/run.py report` refaz o relatório.
- O harness gerado serve para comparar o solpbt com outras ferramentas em qualquer arquivo que a
  CLI aceita, não só nos estudos de caso.
- O contraexemplo do motor ganhou `cxCalls`, e a CLI mostra os passos executados até a falha.
  Os goldens da CLI mudaram só nessa linha.
