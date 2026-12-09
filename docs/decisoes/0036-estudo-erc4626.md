# ADR 0036 — Estudo de caso: cofre ERC-4626

- **Status:** aceita (2026-12-07)
- **Refina:** ADR 0028 (estudos de caso), ADR 0029 (experimentos)

## Contexto

Os três estudos da F11b cobrem aleatoriedade do bloco, reentrância, overflow em `unchecked`,
controle de acesso e a contabilidade de um token. Faltavam defeitos de arredondamento, de
manipulação de preço por doação (uma transferência direta ao contrato, fora das funções dele) e
de composição entre dois contratos que dependem um do outro, que são os achados mais comuns de
auditoria em DeFi. Um cofre ERC-4626 (EIP-4626) tem os três.

Um ERC-721 foi avaliado e descartado por enquanto: `safeTransferFrom` chama
`onERC721Received(..., bytes)` só quando o destino é um contrato (`to.code.length`), e `bytes`
dinâmico e `address.code` estão fora do MiniSol (`tests/minisol/out/dynamic-bytes.sol`,
`tests/minisol/out/address-code.sol`). Sem esse retorno de chamada, a classe de defeito própria do
padrão (a reentrância pelo receptor) some, e o resto repete o estudo do ERC-20.

## Decisão

1. **Arquivo.** `case-studies/ERC4626.sol`, rodado pela CLI com o orçamento de
   `case-studies/solpbt.toml`:
   - `Asset`, o token dos ativos: um ERC-20 de teste com emissão livre (`mint`) até `CAP = 2^120`;
   - `IERC4626`: as funções do padrão menos `name`, `symbol`, `decimals` e as `max*`, e as do
     ERC-20 das cotas;
   - `Vault`, a versão correta, como no OpenZeppelin: uma cota e um ativo virtuais na conversão
     (`assets * (totalSupply + 1) / (totalAssets() + 1)`), `previewMint` e `previewWithdraw`
     arredondando para cima e as demais para baixo, e `totalAssets` como o saldo do cofre no
     token (uma doação conta);
   - três variantes, cada uma uma cópia de `Vault` com um defeito só, num trecho marcado
     `// BUG:` (um `diff` contra `Vault` mostra só esse trecho):

     | Variante | Defeito |
     |---|---|
     | `VaultWithdrawRoundsDown` | `previewWithdraw` arredonda as cotas para baixo |
     | `VaultNoOffset` | sem a cota e o ativo virtuais: o cofre vazio converte 1:1, e uma doação infla o preço (ataque de inflação) |
     | `VaultOpenRedeem` | `redeem` não gasta a allowance de cotas quando quem chama não é o dono |

   - `Depositor`, uma vítima com código, recebida pelo construtor do teste, como o `Gambler` do
     BlackJack, e `VaultTest`, o contrato de teste.

2. **Conversão sem mulDiv de 512 bits.** O OpenZeppelin calcula `x * y / d` com 512 bits
   intermediários em assembly, e o MiniSol não tem assembly nem `mulmod`. O cofre usa a conta com
   aritmética conferida, e o teto do token mantém os produtos abaixo de 2^256. Sem o teto, a
   primeira campanha da versão correta falhou em 70 sequências: um depósito de 2^128 fez
   `convertToAssets` estourar, e o invariante reverteu. É um defeito real da conta ingênua, que
   fica registrado aqui em vez de virar uma variante, porque a versão correta não teria como
   evitá-lo no MiniSol.

3. **Propriedades** (`VaultTest`):
   - `invariant_backed`: as cotas valem no máximo o que o cofre guarda
     (`convertToAssets(totalSupply) ≤ totalAssets`);
   - `withdrawBurns(assets)`: um saque positivo queima cotas;
   - `redeemWithoutAllowance(owner, shares)`: resgatar as cotas de outro sem allowance reverte;
   - `inflation(seed, donation, victim)`: a partir do cofre vazio, o teste deposita `seed`, doa
     `donation`, o `Depositor` deposita `victim`, e o teste resgata as suas cotas; ele recebe no
     máximo o que pôs.

   O ataque só começa do cofre vazio, que é o cenário real (o primeiro depositante). Num cofre com
   cotas ou ativos, quem deposita perde para os outros cotistas até o valor de uma cota no
   arredondamento, mesmo na versão correta, e o teste pode ganhar essa sobra sem ataque nenhum: a
   primeira versão da propriedade, sem a condição, falhou na versão correta por 1 wei, depois de
   uma doação deixada no cofre vazio por um passo anterior. Uma busca exaustiva da conta, a partir
   do cofre vazio (`seed` < 80, `donation` e `victim` < 150, 1,8 milhão de casos), não achou lucro
   na versão correta e achou em 751 718 casos sem os virtuais. A segurança do OpenZeppelin é essa:
   a vítima ainda pode receber zero cotas depois de uma doação grande, mas o atacante perde mais do
   que ganha.

4. **Experimentos.** `experiments/run.py` ganha o estudo, com 100 dos 138 mutantes válidos
   sorteados, como no BlackJack, e passa a tirar de `STUDIES` o contrato de teste e a versão
   correta de cada estudo, sem nomes fixos no código. O estudo entra na rodada do ADR 0035.

## Verificação

- 100 sementes (1 a 100) com o orçamento dos estudos e a configuração de detecção dos
  experimentos (`candidates = 1`, `shrink-budget = 0`):

  | Campanha | Falhas | Sequência (p10; mediana; p90) |
  |---|---|---|
  | `Vault` (correta) | 0/100 | — |
  | `VaultNoOffset` | 100/100 | 72; 389; 806 |
  | `VaultWithdrawRoundsDown` | 100/100 | 1 194; 2 980; 4 681 |
  | `VaultOpenRedeem` | 94/100 | 2 432; 4 407; 7 227 |

  O `VaultOpenRedeem` é o mais difícil: pede que o `Depositor` tenha cotas e que o gerador escolha
  o `Depositor` como dono num `redeemWithoutAllowance`.
- Golden `case-studies/expected.txt` (semente 10): contraexemplos de 2, 1 e 2 passos. O job `cli`
  do CI passa a esperar 14 contraexemplos exportados.
- `scripts/check-pbt-export.py --root case-studies`: os 14 contraexemplos falham no EVM, legado e
  via-IR, depois de refazer os passos. `scripts/check-corpus.py` compila o arquivo no solc 0.8.39
  com os dois geradores.
- `experiments/run.py prepare` gera o harness das quatro campanhas e os mutantes. Uma rodada de
  conferência (semente 1, oito execuções em paralelo, sem gravar os resultados) rodou as quatro
  ferramentas sem erro: a versão correta passou nas quatro; o solpbt, o Foundry e o Medusa acharam
  as três variantes, e o Echidna só o `VaultNoOffset`. Os tempos dessa rodada não valem para
  comparação.
- Na rodada de 2026-12-07 (ADR 0029, 10 sementes), o solpbt achou as três variantes em todas as
  sementes; o Medusa achou o `VaultOpenRedeem` em 8 de 10, o Foundry o `VaultNoOffset` em 7, e o
  Echidna as três em 7, 3 e 4 de 10 (`VaultNoOffset`, `VaultOpenRedeem`,
  `VaultWithdrawRoundsDown`). Dos 100 mutantes, 47 morreram em alguma ferramenta: 44 no Medusa e
  no Foundry, 42 no solpbt e 35 no Echidna.

## Consequências

- O relatório e os READMEs contam 4 estudos e 14 variantes, e os números da comparação incluem o
  cofre.
- Com `bytes` dinâmico e `address.code` no MiniSol, um estudo ERC-721 com `safeTransferFrom`
  passa a fazer sentido.
