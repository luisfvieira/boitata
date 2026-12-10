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
- todas as ferramentas recebem o mesmo número de chamadas (um alvo: o item 5 dá o que cada uma
  fez).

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

   O orçamento é um alvo, não um número exato. Nas campanhas sem falha da rodada de 2026-12-10
   (coluna `calls` dos CSVs), o Echidna e o Foundry fizeram 116 010 chamadas em todas, o solpbt
   de 114 485 a 117 281 (as sequências têm tamanho sorteado, e a soma muda com a semente; nos
   mutantes, com a semente 1, foram 116 178) e o Medusa de 116 025 a 128 593 (mediana de cerca de
   119 mil), porque passa do `testLimit`. A diferença favorece o Medusa na detecção e pesa no
   tempo dele em até 11%, menos que as diferenças de tempo entre as ferramentas.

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

A tabela completa está em `experiments/RESULTADOS.md` (18 campanhas com 10 sementes e 332
mutantes com uma semente, nas quatro ferramentas, 2 048 execuções). Os números abaixo são da
rodada de 2026-12-10, com os quatro estudos (o cofre ERC-4626 do
[ADR 0036](0036-estudo-erc4626.md)), as propriedades do [ADR 0035](0035-propriedades-dos-estudos.md)
e o gerador de inteiros e a conferência do `Gambler` do
[ADR 0037](0037-ordem-de-grandeza-e-cei.md). As rodadas anteriores: 2026-12-01 (`v0.1.0`) e
2026-12-05 (`v0.2.0`), com três estudos e as propriedades da F11b; 2026-12-07 (`v0.2.0`), com os
quatro estudos e as propriedades do ADR 0035. O efeito de cada mudança está no ADR dela.

- **Detecção nas variantes** (14 variantes com 10 sementes, 140 campanhas):

  | Ferramenta | Achadas | Rodada de 2026-12-07 |
  |---|---|---|
  | solpbt | 140 | 139 |
  | Medusa | 138 | 135 |
  | Foundry | 131 | 130 |
  | Echidna | 111 | 111 |

  Nenhuma ferramenta acusou falha nas versões corretas. O solpbt, o Medusa e o Foundry acharam as
  14 variantes em alguma semente, e o Echidna, 13. Onde cada uma falhou:
  - Echidna: não achou o `TokenInfiniteAllowance` em nenhuma semente; achou o `VaultOpenRedeem`
    em 3 de 10, o `VaultWithdrawRoundsDown` em 4, o `VaultNoOffset` em 7, o
    `BlackJackNoAccessControl` em 8 e o `TokenSelfTransfer` em 9.
  - Foundry: achou o `VaultNoOffset` em 7 de 10 e o `BlackJackReentrant`, o `BlackJackUnchecked`
    e o `TokenInfiniteAllowance` em 8.
  - Medusa: achou o `TokenInfiniteAllowance` e o `VaultWithdrawRoundsDown` em 9 de 10.
  - solpbt: achou todas em todas as sementes.

  Entre as rodadas, só o BlackJack e o gerador do solpbt mudaram; as outras diferenças são do
  acaso das sementes (e do Medusa, que não aceita semente).
- **Tempo.** O tempo de uma campanha correta inteira, com cerca de 116 mil chamadas, ficou:

  | Ferramenta | Tempo |
  |---|---|
  | solpbt | 1,8–5,2 s |
  | Foundry | 5,6–8,7 s |
  | Medusa | 33–87 s |
  | Echidna | 87–271 s |

  Todas rodaram com um worker. O interpretador extraído, com o Keccak extraído, é mais rápido
  que o EVM das outras ferramentas neste uso. Nas outras três, cada passo passa pelo harness
  (um `prank` e uma chamada a mais). Nas variantes, o solpbt chega à detecção em até 1,4 s
  (mediana), e o Echidna em até 57 s.
- **Chamadas até a detecção.** Só o solpbt e o Foundry as informam. O solpbt precisa de menos
  chamadas nos defeitos rasos, porque as sequências começam curtas:
  - `BlackJackBlockRandom`: 156 contra 1 324;
  - `TokenSelfTransfer`: 237 contra 1 500;
  - `BlackJackUnchecked`: 982 contra 40 349;
  - `VaultNoOffset`: 270 contra 24 717.

  O Foundry, guiado por cobertura, precisa de menos chamadas em vários defeitos de vários passos:
  - `TokenUnchecked`: 1 346 contra 8 342;
  - `BankReentrant`: 3 204 contra 5 624;
  - `BlackJackNoAccessControl`: 5 484 contra 31 014;
  - `BlackJackReentrant`: 20 787 contra 22 558;
  - `VaultOpenRedeem`: 953 contra 41 492;
  - `VaultWithdrawRoundsDown`: 6 340 contra 12 194.
- **Tamanho do contraexemplo.** É o mesmo nas quatro ferramentas (1 a 3 passos), com duas
  exceções: o Foundry deixa 3 passos no `BlackJackNoAccessControl`, onde as outras deixam 2, e,
  no `BlackJackReentrant`, o Echidna deixa 3 e o Foundry 4, onde o solpbt e o Medusa deixam 2.
- **Mutantes.** Dos 332 (Bank 56, ERC20 76, BlackJack 100 e ERC-4626 100), as ferramentas
  mataram 108 (33%) juntas:

  | Ferramenta | Mortos | Rodada de 2026-12-07 |
  |---|---|---|
  | Medusa | 104 | 104 |
  | solpbt | 102 | 101 |
  | Foundry | 101 | 100 |
  | Echidna | 85 | 85 |

  Quatro mutantes foram mortos só pelo Medusa, cada um na sua única execução: um `reveal` com a
  fase negada (`BlackJack/m0074`, por `invariant_onlyPlayerDraws`), um `transfer` do cofre com
  `/=` no lugar de `-=` no saldo de quem envia (`ERC4626/m0026`) e dois `spendAllowance` que
  comparam endereços com `>` e `>=` no lugar de `!=` (`ERC4626/m0099` e `m0100`).

  Fora esses, o solpbt perdeu dois mutantes que o Medusa e o Foundry mataram: um `join` do
  BlackJack que cobre só `msg.value - 2` além da aposta (`BlackJack/m0054`) e um `mulDiv` que
  subtrai o arredondamento para cima em vez de somá-lo (`ERC4626/m0074`). Com as sementes 2 a
  11, o solpbt mata o m0074 em 7, o m0026 em 5 e o m0054 em 2, e não mata o `BlackJack/m0074`;
  o ADR 0035 já o registrava como raro (o Echidna o matou na rodada de 2026-12-05, e nenhuma
  ferramenta na de 2026-12-07). Os m0099 e m0100 dependem da ordem dos endereços, que muda entre
  o solpbt e o harness. O `burnShares` com `totalSupply *= shares` (`ERC4626/m0131`), que só
  quebra a invariante com um depósito da ordem de 10³⁵ e que só o Foundry matava, agora morre
  também no solpbt (27 863 chamadas), com o sorteio de ordem de grandeza do ADR 0037.

  O Echidna perdeu 23 mortos: os mesmos 7 do `Token` (cinco no `_spendAllowance`, o ponto cego do
  `TokenInfiniteAllowance`, e dois que trocam `-` por `/` no saldo), 4 do BlackJack e 12 do
  ERC-4626. O Foundry perdeu 7 (dois do `withdraw` do Bank, o `join` sem o `revert` da fase e o
  `reveal` do BlackJack, e três do cofre) e o Medusa 4 (o m0131, um `previewRedeem` que arredonda
  para cima e dois `spendAllowance` que comparam endereços com `<` e `<=`).

  Os 224 vivos mostram sobretudo o limite das propriedades dos estudos, não das ferramentas. Os
  contratos de teste conferem solvência, conservação, controle de acesso, cobertura das apostas e
  imprevisibilidade, e não o comportamento funcional. Por exemplo:
  - um `deposit` que não credita o saldo mantém o banco solvente;
  - uma taxa diferente não quebra propriedade nenhuma;
  - um pagamento menor no BlackJack também não.

  A nota de mutação mede a força das propriedades tanto quanto a das ferramentas.

## Decisão sobre as propriedades dos estudos (revisável)

> Revista pelo [ADR 0035](0035-propriedades-dos-estudos.md), que fortaleceu as propriedades do
> BlackJack e do Bank; os números da seção Resultados já são os das propriedades novas e dos quatro
> estudos. O texto abaixo é o da decisão original, com os números da rodada de 2026-12-01.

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
