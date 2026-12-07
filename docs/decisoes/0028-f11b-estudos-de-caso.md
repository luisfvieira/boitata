# ADR 0028 — F11b: estudos de caso

- **Status:** aceita (F11b, 2026-11-30)
- **Refina:** D8 do plano, ADR 0023 (motor PBT), ADR 0025 (CLI)
- **Estendida por:** ADR 0035 (propriedades mais fortes), ADR 0036 (cofre ERC-4626)

## Contexto

A F11 foi dividida em três PRs (ADR 0026): F11a (`keccak256`), F11b (estudos de caso) e F11c
(mutação e comparação com Echidna, Foundry e Medusa). A F11b escreve os estudos de caso do plano
(o BlackJack do D8, um ERC-20 e um banco) e, por decisão do usuário:

- os estudos são arquivos `.sol` rodados pela CLI, como um usuário faria, e não exemplos com
  gêmeo na EDSL, golden do pretty-printer e testes do interpretador;
- o BlackJack tem as regras essenciais do cassino, sem divisão, dobra nem seguro;
- os exemplos ganham contratos de teste, para que `solpbt test examples` confira propriedades
  e não só a ausência de `Panic`.

O MiniSol não cria contratos a partir de contratos, então o contrato de teste recebe pelo
construtor os contratos que observa (ADR 0025). Uma `property_*` precisa ser `view` ou `pure`.

## Decisão

1. **Diretório `case-studies/`.** Cada arquivo tem uma interface, a versão correta, variantes
   com um defeito conhecido cada uma (marcado `// BUG:`, o resto do código igual ao da versão
   correta) e um contrato de teste que recebe a interface. A CLI roda uma campanha para cada
   implementação. `case-studies/solpbt.toml` dá o orçamento, e `case-studies/foundry.toml` é o
   projeto dos contraexemplos exportados, que importam o arquivo testado e servem de testes de
   regressão.

2. **BlackJack** (`BlackJack.sol`). Uma banca e um jogador por mesa:
   - baralho infinito sorteado do hash, ás valendo 1 ou 11, a banca comprando até 17;
   - o natural paga 3:2 e a vitória paga 1:1;
   - os pagamentos ficam em créditos, sacados com `withdraw`.

   O sorteio usa *commit-reveal*: a banca abre a mesa com o hash da semente e o bankroll, o
   jogador entra com a aposta e uma semente, a banca revela, e o baralho é o hash das duas. A
   banca que não revela em `TIMEOUT` perde o maior prêmio possível. As variantes:

   | Variante | Defeito |
   |---|---|
   | `BlackJackBlockRandom` | cartas sorteadas de `block.timestamp` e `block.prevrandao` na entrada do jogador |
   | `BlackJackReentrant` | `withdraw` zera o crédito depois de enviar o ether |
   | `BlackJackUnchecked` | `join` só cobre a aposta, não o natural, e `settle` subtrai em `unchecked` |
   | `BlackJackNoAccessControl` | `hit` não confere que quem pede é o jogador |

   O contrato de teste é a banca: guarda a semente, revela, e o handler `round` faz uma rodada
   inteira num passo. O jogador é outro contrato do arquivo, `Gambler`, recebido pelo
   construtor: ele conta os próprios `hit`s, anota a semente que calcularia com o bloco e, com
   `cashOut(true)`, reentra em `withdraw`. O jogador precisa ser outro endereço: numa mesa em
   que o mesmo endereço é banca e jogador, o overflow some (o crédito volta ao mesmo dono) e a
   soma conferida reverte. As invariantes:
   - `invariant_solvent`: a mesa guarda os créditos conhecidos e os potes;
   - `invariant_covered`: o bankroll de cada mesa cobre o natural além da aposta (acrescentada
     pelo [ADR 0035](0035-propriedades-dos-estudos.md), com a função `stake` na interface);
   - `invariant_onlyPlayerDraws`: a mão do `Gambler` tem 2 cartas mais os `hit`s dele;
   - `invariant_unpredictableDeck`: a semente do baralho não é a que o jogador calcula com o
     bloco ao apostar.

3. **ERC-20** (`ERC20.sol`). `Token` segue o EIP-20 sem `name` e `symbol`, porque o núcleo ainda
   não tem `string`. As variantes:

   | Variante | Defeito |
   |---|---|
   | `TokenSelfTransfer` | `_transfer` lê os dois saldos antes de gravar (transferência para si mesmo) |
   | `TokenUnchecked` | a conferência do saldo só em `transfer`, e `_transfer` subtrai em `unchecked` |
   | `TokenInfiniteAllowance` | `transferFrom` confere a allowance sem gastá-la |
   | `TokenOpenBurn` | `burnFrom` sem a allowance |

   O teste tem a invariante de conservação (os saldos dos atores e do teste somam no máximo
   `totalSupply`) e verificações no estilo do crytic/properties. Elas são funções comuns que
   terminam num `assert`, porque mudam o estado e uma `property_*` não pode. O `Panic(0x01)`
   conta como falha, como no modo de asserções do Echidna.

4. **Bank** (`Bank.sol`). Depósitos, saques com taxa de 1% e taxas recolhidas pelo dono. As
   variantes:

   | Variante | Defeito |
   |---|---|
   | `BankReentrant` | os efeitos vêm depois do pagamento |
   | `BankUnchecked` | confere o ether do banco, não o saldo de quem saca, e subtrai em `unchecked` |
   | `BankOpenFees` | `collectFees` sem o dono |

   A reentrância fica com o atacante gerado (ADR 0023), sem atacante escrito à mão. Desde o
   ADR 0035, o banco expõe a lista de quem já depositou, e a invariante de solvência soma o saldo
   de todos, o atacante incluído.

5. **Orçamento.** O padrão da CLI (500 sequências, cerca de 6 mil chamadas) acha os defeitos
   rasos. Os do BlackJack precisam de uma rodada completa, e o overflow só aparece num natural
   (cerca de 5% das mãos) com a aposta entre 2/3 do bankroll e o bankroll. O passo é sorteado
   entre todas as funções dos alvos (umas 60 no BlackJack, contando as `view` e as do atacante
   gerado). Os estudos usam 10 000 sequências, cerca de 116 mil chamadas, na ordem do padrão do
   Echidna (`testLimit` 50 000) e do Foundry (256 execuções de profundidade 500).

   Medição com as sementes 1 a 10. "Sequência" é o número da sequência que achou a falha, com
   as sequências crescendo até 30 passos na primeira metade da campanha:

   | Variante | Achada | Sequência (mediana; faixa) | Passos do contraexemplo |
   |---|---|---|---|
   | `BlackJackBlockRandom` | 10/10 | 88; 4–219 | 1 |
   | `BlackJackReentrant` | 10/10 | 5020; 3110–8240 | 2–3 |
   | `BlackJackUnchecked` | 8/10 | 6776; 1049–9915 | 1–3 |
   | `BlackJackNoAccessControl` | 10/10 | 5017; 2486–7945 | 2 |
   | `TokenSelfTransfer` | 10/10 | 237; 10–664 | 1 |
   | `TokenUnchecked` | 10/10 | 2232; 1108–3556 | 2 |
   | `TokenInfiniteAllowance` | 10/10 | 4907; 2430–8817 | 2 |
   | `TokenOpenBurn` | 10/10 | 325; 28–624 | 1 |
   | `BankReentrant` | 8/10 | 4164; 2641–8079 | 3–4 |
   | `BankUnchecked` | 10/10 | 642; 428–749 | 2 |
   | `BankOpenFees` | 10/10 | 10; 3–20 | 1 |

   As versões corretas passaram nas dez sementes.

6. **Contratos de teste nos exemplos.** Cada exemplo ganhou um contrato `<Nome>Test` com
   invariantes que valem sempre, porque o job `cli` do CI os roda com a semente da execução.
   - Adoption, AdoptionM1, CoinFlip, Crowdfund, FeeVault, Ledger, MyTokenM1, Payroll, Registry,
     Timelock, Vault e Bank têm invariantes.
   - Catalog tem uma verificação com `assert`.
   - ValueTypes tem `property_*` sobre as funções puras.
   - Ficam sem contrato de teste os exemplos com bugs plantados de propósito
     (`MyTokenM1SelfTransfer` e `MyTokenM1Unchecked`). Os testes de `tests/pbt` e as variantes
     do ERC-20 cobrem esses bugs.
   - O `BankTest` de `examples/Bank.sol` recebe `Bank`, não a interface, e o banco vulnerável
     fica para `case-studies/Bank.sol` e `tests/pbt/BankSolvency.sol`.
   - Com um contrato de teste no arquivo, só ele é raiz (ADR 0025), então `Attacker` e `Saver`
     deixam de ser campanhas próprias. O `VaultTest` os recebe pelo construtor.

7. **Conferências.**
   - A saída de `solpbt test` em `case-studies/` com `--seed 10` é golden
     (`case-studies/expected.txt`, nos testes de `solpbt-cli`): as versões corretas passam e as
     11 variantes falham.
   - O job `cli` do CI roda os estudos com a Action, exporta os contraexemplos e confere com
     `scripts/check-pbt-export.py --root case-studies` que os 11 falham no EVM nos dois
     geradores.
   - `scripts/check-corpus.py` compila `case-studies/` com o `solc`, e a suíte de aceitação do
     parser os lê.

## Consequências

- Os estudos são o material da F11c: os mesmos arquivos servem para os mutantes e para a
  comparação com Echidna, Foundry e Medusa, que também testam por handlers.
- Protocolos de vários passos precisam de handlers no contrato de teste (como `round`). O passo
  é sorteado entre todas as funções, `view` inclusive, e o atacante gerado dobra as funções que
  mudam o estado. A F11c mede o efeito disso contra as outras ferramentas.
- O Keccak extraído (cerca de 120 µs por hash, ADR 0026) domina o tempo do BlackJack: o golden
  dos estudos leva cerca de 50 s.
- O golden da CLI dos exemplos (`tests/cli/expected.txt`) mudou: as campanhas dos exemplos são
  os contratos de teste.
