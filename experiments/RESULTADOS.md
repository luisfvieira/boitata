# Resultados da F11c: mutantes e comparação com Echidna, Medusa e Foundry

Gerado por `experiments/run.py report` a partir de `experiments/results/*.csv`. O método está no
[ADR 0029](../docs/decisoes/0029-f11c-mutacao-comparacao.md).

## Estudos de caso

Cada célula: sementes (de 10) em que a ferramenta achou a falha, mediana do tempo de fuzzing
até a detecção (s), mediana das chamadas até a detecção (só o solpbt e o Foundry as informam
com exatidão) e mediana do tamanho do contraexemplo reduzido (passos). Nas versões corretas,
a célula traz as execuções sem falha e a mediana do tempo da campanha inteira (cerca de 116
mil chamadas).

| Campanha | solpbt | echidna | medusa | foundry |
|---|---|---|---|---|
| `BankTest[IBank=Bank]` | 10/10 ok · 2.0 s | 10/10 ok · 105 s | 10/10 ok · 33.1 s | 10/10 ok · 5.7 s |
| `BankTest[IBank=BankOpenFees]` | 10/10 · 0.01 s · 10 ch · 1 p | 10/10 · 0.04 s · — ch · 1 p | 10/10 · 0.01 s · — ch · 1 p | 10/10 · 0.00 s · 18 ch · 1 p |
| `BankTest[IBank=BankReentrant]` | 8/10 · 0.47 s · 27100 ch · 3 p | 8/10 · 21.1 s · — ch · 3 p | 4/10 · 20.5 s · — ch · 3 p | 5/10 · 1.8 s · 37528 ch · 8 p |
| `BankTest[IBank=BankUnchecked]` | 10/10 · 0.02 s · 870 ch · 2 p | 10/10 · 0.48 s · — ch · 2 p | 10/10 · 0.04 s · — ch · 2 p | 10/10 · 0.04 s · 460 ch · 2 p |
| `BlackJackTest[IBlackJack=BlackJack]` | 10/10 ok · 5.0 s | 10/10 ok · 240 s | 10/10 ok · 78.1 s | 10/10 ok · 8.7 s |
| `BlackJackTest[IBlackJack=BlackJackBlockRandom]` | 10/10 · 0.02 s · 88 ch · 1 p | 10/10 · 0.68 s · — ch · 1 p | 10/10 · 0.10 s · — ch · 1 p | 10/10 · 0.08 s · 1131 ch · 1 p |
| `BlackJackTest[IBlackJack=BlackJackNoAccessControl]` | 10/10 · 1.5 s · 38770 ch · 2 p | 9/10 · 48.5 s · — ch · 2 p | 10/10 · 4.1 s · — ch · 2 p | 10/10 · 0.65 s · 9152 ch · 2 p |
| `BlackJackTest[IBlackJack=BlackJackReentrant]` | 10/10 · 1.6 s · 39092 ch · 2 p | 10/10 · 24.4 s · — ch · 2 p | 10/10 · 2.8 s · — ch · 4 p | 9/10 · 1.2 s · 18807 ch · 3 p |
| `BlackJackTest[IBlackJack=BlackJackUnchecked]` | 8/10 · 2.6 s · 65996 ch · 1 p | 9/10 · 48.6 s · — ch · 1 p | 10/10 · 4.3 s · — ch · 2 p | 0/10 · — s · — ch · — p |
| `TokenTest[IERC20=Token]` | 10/10 ok · 2.1 s | 10/10 ok · 111 s | 10/10 ok · 39.1 s | 10/10 ok · 5.6 s |
| `TokenTest[IERC20=TokenInfiniteAllowance]` | 10/10 · 0.67 s · 37738 ch · 2 p | 0/10 · — s · — ch · — p | 9/10 · 5.5 s · — ch · 2 p | 8/10 · 1.3 s · 25372 ch · 2 p |
| `TokenTest[IERC20=TokenOpenBurn]` | 10/10 · 0.02 s · 325 ch · 1 p | 10/10 · 3.7 s · — ch · 1 p | 10/10 · 0.08 s · — ch · 1 p | 10/10 · 0.03 s · 292 ch · 1 p |
| `TokenTest[IERC20=TokenSelfTransfer]` | 10/10 · 0.02 s · 237 ch · 1 p | 9/10 · 7.6 s · — ch · 1 p | 10/10 · 0.39 s · — ch · 1 p | 10/10 · 0.08 s · 1500 ch · 1 p |
| `TokenTest[IERC20=TokenUnchecked]` | 10/10 · 0.20 s · 8342 ch · 2 p | 10/10 · 6.9 s · — ch · 2 p | 10/10 · 0.42 s · — ch · 2 p | 10/10 · 0.08 s · 1346 ch · 2 p |

## Mutantes

Mutantes mortos (a campanha da versão correta falha) sobre os mutantes executados, por estudo e
por ferramenta, com uma semente. "Alguma" conta os mortos por pelo menos uma ferramenta;
"só ela" conta os que só aquela ferramenta matou.

| Estudo | Mutantes | solpbt | echidna | medusa | foundry | Alguma |
|---|---|---|---|---|---|---|
| Bank | 52 | 14/52 (27%) · só ela: 0 | 14/52 (27%) · só ela: 0 | 14/52 (27%) · só ela: 0 | 14/52 (27%) · só ela: 0 | 14 (27%) |
| ERC20 | 76 | 30/76 (39%) · só ela: 0 | 23/76 (30%) · só ela: 0 | 28/76 (37%) · só ela: 0 | 30/76 (39%) · só ela: 0 | 30 (39%) |
| BlackJack | 100 | 10/100 (10%) · só ela: 0 | 10/100 (10%) · só ela: 1 | 11/100 (11%) · só ela: 0 | 10/100 (10%) · só ela: 0 | 12 (12%) |
| Total | 228 | 54/228 (24%) · só ela: 0 | 47/228 (21%) · só ela: 1 | 53/228 (23%) · só ela: 0 | 54/228 (24%) · só ela: 0 | 56 (25%) |

Tempo mediano por mutante (s), mortos e vivos:

| Ferramenta | Mortos | Vivos |
|---|---|---|
| solpbt | 0.01 | 3.8 |
| echidna | 1.1 | 119 |
| medusa | 0.12 | 60.1 |
| foundry | 0.02 | 7.2 |

Por operador (mortos por alguma ferramenta / total):

| Operador | solpbt | echidna | medusa | foundry | Alguma |
|---|---|---|---|---|---|
| AOR | 24/79 | 18/79 | 22/79 | 23/79 | 24/79 |
| LIT | 2/23 | 2/23 | 2/23 | 2/23 | 2/23 |
| LOR | 0/1 | 0/1 | 0/1 | 0/1 | 0/1 |
| NEG | 5/14 | 4/14 | 5/14 | 5/14 | 5/14 |
| ROR | 11/73 | 12/73 | 11/73 | 11/73 | 12/73 |
| SDL | 12/38 | 11/38 | 13/38 | 13/38 | 13/38 |

### Mutantes vivos em todas as ferramentas

| Mutante | Operador | Lugar | Original | Mutante |
|---|---|---|---|---|
| Bank/m0001 | LIT | Bank.FEE_BPS | `uint256 public constant FEE_BPS = 100;` | `uint256 public constant FEE_BPS = 0;` |
| Bank/m0002 | LIT | Bank.FEE_BPS | `uint256 public constant FEE_BPS = 100;` | `uint256 public constant FEE_BPS = 101;` |
| Bank/m0003 | SDL | Bank.deposit | `balances[msg.sender] += msg.value;` | `` |
| Bank/m0004 | AOR | Bank.deposit | `balances[msg.sender] += msg.value;` | `balances[msg.sender] -= msg.value;` |
| Bank/m0005 | AOR | Bank.deposit | `balances[msg.sender] += msg.value;` | `balances[msg.sender] *= msg.value;` |
| Bank/m0006 | AOR | Bank.deposit | `balances[msg.sender] += msg.value;` | `balances[msg.sender] /= msg.value;` |
| Bank/m0007 | AOR | Bank.deposit | `balances[msg.sender] += msg.value;` | `balances[msg.sender] %= msg.value;` |
| Bank/m0008 | NEG | Bank.withdraw | `if (balance < amount)` | `if (!(balance < amount))` |
| Bank/m0009 | ROR | Bank.withdraw | `if (balance < amount)` | `if (balance <= amount)` |
| Bank/m0010 | ROR | Bank.withdraw | `if (balance < amount)` | `if (balance > amount)` |
| Bank/m0011 | ROR | Bank.withdraw | `if (balance < amount)` | `if (balance >= amount)` |
| Bank/m0012 | ROR | Bank.withdraw | `if (balance < amount)` | `if (balance == amount)` |
| Bank/m0013 | ROR | Bank.withdraw | `if (balance < amount)` | `if (balance != amount)` |
| Bank/m0014 | SDL | Bank.withdraw | `if (balance < amount) revert InsufficientBalance(balance, amount);` | `if (balance < amount) {}` |
| Bank/m0019 | AOR | Bank.withdraw | `balances[msg.sender] = balance - amount;` | `balances[msg.sender] = balance % amount;` |
| Bank/m0020 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount * FEE_BPS + 10000;` |
| Bank/m0021 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount * FEE_BPS - 10000;` |
| Bank/m0022 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount * FEE_BPS * 10000;` |
| Bank/m0023 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount * FEE_BPS % 10000;` |
| Bank/m0024 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = (amount + FEE_BPS) / 10000;` |
| Bank/m0025 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = (amount - FEE_BPS) / 10000;` |
| Bank/m0026 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount / FEE_BPS / 10000;` |
| Bank/m0027 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount % FEE_BPS / 10000;` |
| Bank/m0028 | LIT | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount * FEE_BPS / 0;` |
| Bank/m0029 | LIT | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount * FEE_BPS / 10001;` |
| Bank/m0030 | SDL | Bank.withdraw | `fees += fee;` | `` |
| Bank/m0031 | AOR | Bank.withdraw | `fees += fee;` | `fees -= fee;` |
| Bank/m0032 | AOR | Bank.withdraw | `fees += fee;` | `fees *= fee;` |
| Bank/m0033 | AOR | Bank.withdraw | `fees += fee;` | `fees /= fee;` |
| Bank/m0034 | AOR | Bank.withdraw | `fees += fee;` | `fees %= fee;` |
| Bank/m0038 | AOR | Bank.withdraw | `(bool ok, ) = msg.sender.call{value: amount - fee}("");` | `(bool ok, ) = msg.sender.call{value: amount % fee}("");` |
| Bank/m0039 | NEG | Bank.withdraw | `if (!ok)` | `if (ok)` |
| Bank/m0040 | SDL | Bank.withdraw | `if (!ok) revert TransferFailed();` | `if (!ok) {}` |
| Bank/m0044 | ROR | Bank.collectFees | `if (msg.sender != owner)` | `if (msg.sender > owner)` |
| Bank/m0045 | ROR | Bank.collectFees | `if (msg.sender != owner)` | `if (msg.sender >= owner)` |
| Bank/m0050 | NEG | Bank.collectFees | `if (!ok)` | `if (ok)` |
| Bank/m0051 | SDL | Bank.collectFees | `if (!ok) revert TransferFailed();` | `if (!ok) {}` |
| Bank/m0052 | SDL | Bank.constructor | `constructor() { owner = msg.sender; }` | `constructor() {}` |
| BlackJack/m0005 | ROR | BlackJack.open | `require(msg.value > 0, "no bankroll");` | `require(msg.value < 0, "no bankroll");` |
| BlackJack/m0007 | ROR | BlackJack.open | `require(msg.value > 0, "no bankroll");` | `require(msg.value >= 0, "no bankroll");` |
| BlackJack/m0008 | ROR | BlackJack.open | `require(msg.value > 0, "no bankroll");` | `require(msg.value == 0, "no bankroll");` |
| BlackJack/m0015 | AOR | BlackJack.open | `tableCount += 1;` | `tableCount /= 1;` |
| BlackJack/m0024 | ROR | BlackJack.join | `if (t.banker == address(0) \|\| t.phase != Phase.Open)` | `if (t.banker < address(0) \|\| t.phase != Phase.Open)` |
| BlackJack/m0027 | ROR | BlackJack.join | `if (t.banker == address(0) \|\| t.phase != Phase.Open)` | `if (t.banker >= address(0) \|\| t.phase != Phase.Open)` |
| BlackJack/m0034 | ROR | BlackJack.join | `if (t.banker == address(0) \|\| t.phase != Phase.Open)` | `if (t.banker == address(0) \|\| t.phase == Phase.Open)` |
| BlackJack/m0037 | LOR | BlackJack.join | `if (msg.value == 0 \|\| msg.value + msg.value / 2 > t.bankroll)` | `if (msg.value == 0 && msg.value + msg.value / 2 > t.bankroll)` |
| BlackJack/m0043 | LIT | BlackJack.join | `if (msg.value == 0 \|\| msg.value + msg.value / 2 > t.bankroll)` | `if (msg.value == 1 \|\| msg.value + msg.value / 2 > t.bankroll)` |
| BlackJack/m0048 | ROR | BlackJack.join | `if (msg.value == 0 \|\| msg.value + msg.value / 2 > t.bankroll)` | `if (msg.value == 0 \|\| msg.value + msg.value / 2 != t.bankroll)` |
| BlackJack/m0054 | AOR | BlackJack.join | `if (msg.value == 0 \|\| msg.value + msg.value / 2 > t.bankroll)` | `if (msg.value == 0 \|\| msg.value + (msg.value - 2) > t.bankroll)` |
| BlackJack/m0057 | LIT | BlackJack.join | `if (msg.value == 0 \|\| msg.value + msg.value / 2 > t.bankroll)` | `if (msg.value == 0 \|\| msg.value + msg.value / 0 > t.bankroll)` |
| BlackJack/m0063 | SDL | BlackJack.join | `t.deadline = block.timestamp + TIMEOUT;` | `` |
| BlackJack/m0064 | AOR | BlackJack.join | `t.deadline = block.timestamp + TIMEOUT;` | `t.deadline = block.timestamp - TIMEOUT;` |
| BlackJack/m0066 | AOR | BlackJack.join | `t.deadline = block.timestamp + TIMEOUT;` | `t.deadline = block.timestamp / TIMEOUT;` |
| BlackJack/m0077 | ROR | BlackJack.reveal | `if (keccak256(abi.encode(houseSeed)) != t.commitment)` | `if (keccak256(abi.encode(houseSeed)) < t.commitment)` |
| BlackJack/m0079 | ROR | BlackJack.reveal | `if (keccak256(abi.encode(houseSeed)) != t.commitment)` | `if (keccak256(abi.encode(houseSeed)) > t.commitment)` |
| BlackJack/m0100 | AOR | BlackJack.hit | `t.deadline = block.timestamp + TIMEOUT;` | `t.deadline = block.timestamp - TIMEOUT;` |
| BlackJack/m0105 | ROR | BlackJack.hit | `if (t.playerTotal > 21) {` | `if (t.playerTotal < 21) {` |
| BlackJack/m0108 | ROR | BlackJack.hit | `if (t.playerTotal > 21) {` | `if (t.playerTotal == 21) {` |
| BlackJack/m0114 | NEG | BlackJack.stand | `if (t.phase != Phase.Dealt)` | `if (!(t.phase != Phase.Dealt))` |
| BlackJack/m0124 | ROR | BlackJack.stand | `if (msg.sender != t.player)` | `if (msg.sender > t.player)` |
| BlackJack/m0128 | SDL | BlackJack.stand | `finish(id);` | `` |
| BlackJack/m0131 | ROR | BlackJack.claimTimeout | `if (t.phase != Phase.Joined && t.phase != Phase.Dealt)` | `if (t.phase < Phase.Joined && t.phase != Phase.Dealt)` |
| BlackJack/m0136 | ROR | BlackJack.claimTimeout | `if (t.phase != Phase.Joined && t.phase != Phase.Dealt)` | `if (t.phase != Phase.Joined && t.phase < Phase.Dealt)` |
| BlackJack/m0144 | ROR | BlackJack.claimTimeout | `if (block.timestamp <= t.deadline)` | `if (block.timestamp > t.deadline)` |
| BlackJack/m0146 | ROR | BlackJack.claimTimeout | `if (block.timestamp <= t.deadline)` | `if (block.timestamp == t.deadline)` |
| BlackJack/m0148 | SDL | BlackJack.claimTimeout | `if (block.timestamp <= t.deadline) revert TooEarly(t.deadline);` | `if (block.timestamp <= t.deadline) {}` |
| BlackJack/m0155 | SDL | BlackJack.claimTimeout | `if (t.phase == Phase.Joined) { settle(id, t.bet + t.bet + t.bet / 2); } else {` | `if (t.phase == Phase.Joined) {} else {` |
| BlackJack/m0161 | AOR | BlackJack.claimTimeout | `settle(id, t.bet + t.bet + t.bet / 2);` | `settle(id, t.bet * t.bet + t.bet / 2);` |
| BlackJack/m0164 | AOR | BlackJack.claimTimeout | `settle(id, t.bet + t.bet + t.bet / 2);` | `settle(id, t.bet + t.bet + (t.bet + 2));` |
| BlackJack/m0171 | NEG | BlackJack.cancel | `if (t.banker == address(0) \|\| t.phase != Phase.Open)` | `if (!(t.banker == address(0) \|\| t.phase != Phase.Open))` |
| BlackJack/m0174 | ROR | BlackJack.cancel | `if (t.banker == address(0) \|\| t.phase != Phase.Open)` | `if (t.banker <= address(0) \|\| t.phase != Phase.Open)` |
| BlackJack/m0175 | ROR | BlackJack.cancel | `if (t.banker == address(0) \|\| t.phase != Phase.Open)` | `if (t.banker > address(0) \|\| t.phase != Phase.Open)` |
| BlackJack/m0178 | LIT | BlackJack.cancel | `if (t.banker == address(0) \|\| t.phase != Phase.Open)` | `if (t.banker == address(1) \|\| t.phase != Phase.Open)` |
| BlackJack/m0180 | ROR | BlackJack.cancel | `if (t.banker == address(0) \|\| t.phase != Phase.Open)` | `if (t.banker == address(0) \|\| t.phase <= Phase.Open)` |
| BlackJack/m0181 | ROR | BlackJack.cancel | `if (t.banker == address(0) \|\| t.phase != Phase.Open)` | `if (t.banker == address(0) \|\| t.phase > Phase.Open)` |
| BlackJack/m0182 | ROR | BlackJack.cancel | `if (t.banker == address(0) \|\| t.phase != Phase.Open)` | `if (t.banker == address(0) \|\| t.phase >= Phase.Open)` |
| BlackJack/m0191 | SDL | BlackJack.cancel | `if (msg.sender != t.banker) revert NotBanker(id);` | `if (msg.sender != t.banker) {}` |
| BlackJack/m0195 | ROR | BlackJack.withdraw | `if (amount == 0)` | `if (amount < 0)` |
| BlackJack/m0196 | ROR | BlackJack.withdraw | `if (amount == 0)` | `if (amount <= 0)` |
| BlackJack/m0206 | AOR | BlackJack.escrow | `return tables[id].bankroll + tables[id].bet;` | `return tables[id].bankroll - tables[id].bet;` |
| BlackJack/m0213 | AOR | BlackJack.deal | `t.deadline = block.timestamp + TIMEOUT;` | `t.deadline = block.timestamp * TIMEOUT;` |
| BlackJack/m0214 | AOR | BlackJack.deal | `t.deadline = block.timestamp + TIMEOUT;` | `t.deadline = block.timestamp / TIMEOUT;` |
| BlackJack/m0231 | LIT | BlackJack.deal | `bool dealerNatural = handValue(t.dealerTotal, t.dealerAces) == 21;` | `bool dealerNatural = handValue(t.dealerTotal, t.dealerAces) == 0;` |
| BlackJack/m0233 | NEG | BlackJack.deal | `if (playerNatural && dealerNatural) {` | `if (!(playerNatural && dealerNatural)) {` |
| BlackJack/m0241 | AOR | BlackJack.deal | `settle(id, t.bet + t.bet + t.bet / 2);` | `settle(id, (t.bet + t.bet) % (t.bet / 2));` |
| BlackJack/m0245 | AOR | BlackJack.deal | `settle(id, t.bet + t.bet + t.bet / 2);` | `settle(id, t.bet % t.bet + t.bet / 2);` |
| BlackJack/m0248 | AOR | BlackJack.deal | `settle(id, t.bet + t.bet + t.bet / 2);` | `settle(id, t.bet + t.bet + t.bet * 2);` |
| BlackJack/m0251 | LIT | BlackJack.deal | `settle(id, t.bet + t.bet + t.bet / 2);` | `settle(id, t.bet + t.bet + t.bet / 3);` |
| BlackJack/m0253 | SDL | BlackJack.deal | `} else if (dealerNatural) { settle(id, 0); }` | `} else if (dealerNatural) {}` |
| BlackJack/m0259 | ROR | BlackJack.finish | `while (handValue(t.dealerTotal, t.dealerAces) < 17) {` | `while (handValue(t.dealerTotal, t.dealerAces) != 17) {` |
| BlackJack/m0268 | ROR | BlackJack.finish | `if (d > 21 \|\| p > d) {` | `if (d == 21 \|\| p > d) {` |
| BlackJack/m0270 | LIT | BlackJack.finish | `if (d > 21 \|\| p > d) {` | `if (d > 0 \|\| p > d) {` |
| BlackJack/m0273 | ROR | BlackJack.finish | `if (d > 21 \|\| p > d) {` | `if (d > 21 \|\| p <= d) {` |
| BlackJack/m0278 | AOR | BlackJack.finish | `settle(id, t.bet + t.bet);` | `settle(id, t.bet - t.bet);` |
| BlackJack/m0279 | AOR | BlackJack.finish | `settle(id, t.bet + t.bet);` | `settle(id, t.bet * t.bet);` |
| BlackJack/m0286 | ROR | BlackJack.finish | `} else if (p == d) {` | `} else if (p >= d) {` |
| BlackJack/m0287 | ROR | BlackJack.finish | `} else if (p == d) {` | `} else if (p != d) {` |
| BlackJack/m0301 | AOR | BlackJack.settle | `credits[t.player] += playerPayout;` | `credits[t.player] *= playerPayout;` |
| BlackJack/m0302 | AOR | BlackJack.settle | `credits[t.player] += playerPayout;` | `credits[t.player] /= playerPayout;` |
| BlackJack/m0303 | AOR | BlackJack.settle | `credits[t.player] += playerPayout;` | `credits[t.player] %= playerPayout;` |
| BlackJack/m0306 | AOR | BlackJack.settle | `credits[t.banker] += bankerPayout;` | `credits[t.banker] *= bankerPayout;` |
| BlackJack/m0307 | AOR | BlackJack.settle | `credits[t.banker] += bankerPayout;` | `credits[t.banker] /= bankerPayout;` |
| BlackJack/m0308 | AOR | BlackJack.settle | `credits[t.banker] += bankerPayout;` | `credits[t.banker] %= bankerPayout;` |
| BlackJack/m0326 | SDL | BlackJack.drawPlayer | `t.playerCount += 1;` | `` |
| BlackJack/m0329 | AOR | BlackJack.drawPlayer | `t.playerCount += 1;` | `t.playerCount /= 1;` |
| BlackJack/m0330 | AOR | BlackJack.drawPlayer | `t.playerCount += 1;` | `t.playerCount %= 1;` |
| BlackJack/m0337 | ROR | BlackJack.drawPlayer | `if (c == 1) {` | `if (c >= 1) {` |
| BlackJack/m0343 | AOR | BlackJack.drawPlayer | `t.playerAces += 1;` | `t.playerAces *= 1;` |
| BlackJack/m0344 | AOR | BlackJack.drawPlayer | `t.playerAces += 1;` | `t.playerAces /= 1;` |
| BlackJack/m0345 | AOR | BlackJack.drawPlayer | `t.playerAces += 1;` | `t.playerAces %= 1;` |
| BlackJack/m0356 | AOR | BlackJack.drawDealer | `t.dealerTotal += c;` | `t.dealerTotal -= c;` |
| BlackJack/m0361 | ROR | BlackJack.drawDealer | `if (c == 1) {` | `if (c < 1) {` |
| BlackJack/m0363 | ROR | BlackJack.drawDealer | `if (c == 1) {` | `if (c > 1) {` |
| BlackJack/m0368 | SDL | BlackJack.drawDealer | `if (c == 1) { t.dealerAces += 1; }` | `if (c == 1) {}` |
| BlackJack/m0372 | AOR | BlackJack.drawDealer | `t.dealerAces += 1;` | `t.dealerAces %= 1;` |
| BlackJack/m0376 | AOR | BlackJack.card | `uint256 r = uint256(keccak256(abi.encode(seed, i))) % 13 + 1;` | `uint256 r = uint256(keccak256(abi.encode(seed, i))) % 13 * 1;` |
| BlackJack/m0377 | AOR | BlackJack.card | `uint256 r = uint256(keccak256(abi.encode(seed, i))) % 13 + 1;` | `uint256 r = uint256(keccak256(abi.encode(seed, i))) % 13 / 1;` |
| BlackJack/m0383 | LIT | BlackJack.card | `uint256 r = uint256(keccak256(abi.encode(seed, i))) % 13 + 1;` | `uint256 r = uint256(keccak256(abi.encode(seed, i))) % 0 + 1;` |
| BlackJack/m0384 | LIT | BlackJack.card | `uint256 r = uint256(keccak256(abi.encode(seed, i))) % 13 + 1;` | `uint256 r = uint256(keccak256(abi.encode(seed, i))) % 14 + 1;` |
| BlackJack/m0388 | ROR | BlackJack.card | `return r > 10 ? 10 : uint8(r);` | `return r <= 10 ? 10 : uint8(r);` |
| BlackJack/m0390 | ROR | BlackJack.card | `return r > 10 ? 10 : uint8(r);` | `return r == 10 ? 10 : uint8(r);` |
| BlackJack/m0394 | LIT | BlackJack.card | `return r > 10 ? 10 : uint8(r);` | `return r > 10 ? 0 : uint8(r);` |
| BlackJack/m0399 | ROR | BlackJack.handValue | `if (aces > 0 && total <= 11) {` | `if (aces <= 0 && total <= 11) {` |
| BlackJack/m0402 | ROR | BlackJack.handValue | `if (aces > 0 && total <= 11) {` | `if (aces != 0 && total <= 11) {` |
| BlackJack/m0403 | LIT | BlackJack.handValue | `if (aces > 0 && total <= 11) {` | `if (aces > 1 && total <= 11) {` |
| BlackJack/m0411 | AOR | BlackJack.handValue | `return total + 10;` | `return total - 10;` |
| ERC20/m0001 | LIT | Token.decimals | `uint8 public constant decimals = 18;` | `uint8 public constant decimals = 0;` |
| ERC20/m0002 | LIT | Token.decimals | `uint8 public constant decimals = 18;` | `uint8 public constant decimals = 19;` |
| ERC20/m0003 | SDL | Token.transfer | `_transfer(msg.sender, to, value);` | `` |
| ERC20/m0004 | LIT | Token.transfer | `return true;` | `return false;` |
| ERC20/m0005 | NEG | Token.approve | `if (spender == address(0))` | `if (!(spender == address(0)))` |
| ERC20/m0006 | ROR | Token.approve | `if (spender == address(0))` | `if (spender < address(0))` |
| ERC20/m0007 | ROR | Token.approve | `if (spender == address(0))` | `if (spender <= address(0))` |
| ERC20/m0008 | ROR | Token.approve | `if (spender == address(0))` | `if (spender > address(0))` |
| ERC20/m0009 | ROR | Token.approve | `if (spender == address(0))` | `if (spender >= address(0))` |
| ERC20/m0010 | ROR | Token.approve | `if (spender == address(0))` | `if (spender != address(0))` |
| ERC20/m0011 | LIT | Token.approve | `if (spender == address(0))` | `if (spender == address(1))` |
| ERC20/m0012 | SDL | Token.approve | `if (spender == address(0)) revert ZeroAddress();` | `if (spender == address(0)) {}` |
| ERC20/m0013 | SDL | Token.approve | `allowance[msg.sender][spender] = value;` | `` |
| ERC20/m0014 | LIT | Token.approve | `return true;` | `return false;` |
| ERC20/m0016 | SDL | Token.transferFrom | `_transfer(from, to, value);` | `` |
| ERC20/m0017 | LIT | Token.transferFrom | `return true;` | `return false;` |
| ERC20/m0018 | SDL | Token.burn | `function burn(uint256 value) external { _burn(msg.sender, value); }` | `function burn(uint256 value) external {}` |
| ERC20/m0020 | SDL | Token.burnFrom | `_burn(from, value);` | `` |
| ERC20/m0021 | NEG | Token._spendAllowance | `if (current < value)` | `if (!(current < value))` |
| ERC20/m0022 | ROR | Token._spendAllowance | `if (current < value)` | `if (current <= value)` |
| ERC20/m0023 | ROR | Token._spendAllowance | `if (current < value)` | `if (current > value)` |
| ERC20/m0024 | ROR | Token._spendAllowance | `if (current < value)` | `if (current >= value)` |
| ERC20/m0025 | ROR | Token._spendAllowance | `if (current < value)` | `if (current == value)` |
| ERC20/m0026 | ROR | Token._spendAllowance | `if (current < value)` | `if (current != value)` |
| ERC20/m0027 | SDL | Token._spendAllowance | `if (current < value) revert InsufficientAllowance(spender, current, value);` | `if (current < value) {}` |
| ERC20/m0033 | NEG | Token._transfer | `if (to == address(0))` | `if (!(to == address(0)))` |
| ERC20/m0034 | ROR | Token._transfer | `if (to == address(0))` | `if (to < address(0))` |
| ERC20/m0035 | ROR | Token._transfer | `if (to == address(0))` | `if (to <= address(0))` |
| ERC20/m0036 | ROR | Token._transfer | `if (to == address(0))` | `if (to > address(0))` |
| ERC20/m0037 | ROR | Token._transfer | `if (to == address(0))` | `if (to >= address(0))` |
| ERC20/m0038 | ROR | Token._transfer | `if (to == address(0))` | `if (to != address(0))` |
| ERC20/m0039 | LIT | Token._transfer | `if (to == address(0))` | `if (to == address(1))` |
| ERC20/m0040 | SDL | Token._transfer | `if (to == address(0)) revert ZeroAddress();` | `if (to == address(0)) {}` |
| ERC20/m0042 | ROR | Token._transfer | `if (fromBalance < value)` | `if (fromBalance <= value)` |
| ERC20/m0046 | ROR | Token._transfer | `if (fromBalance < value)` | `if (fromBalance != value)` |
| ERC20/m0052 | AOR | Token._transfer | `balanceOf[from] = fromBalance - value;` | `balanceOf[from] = fromBalance % value;` |
| ERC20/m0053 | SDL | Token._transfer | `balanceOf[to] += value;` | `` |
| ERC20/m0054 | AOR | Token._transfer | `balanceOf[to] += value;` | `balanceOf[to] -= value;` |
| ERC20/m0056 | AOR | Token._transfer | `balanceOf[to] += value;` | `balanceOf[to] /= value;` |
| ERC20/m0057 | AOR | Token._transfer | `balanceOf[to] += value;` | `balanceOf[to] %= value;` |
| ERC20/m0059 | ROR | Token._burn | `if (fromBalance < value)` | `if (fromBalance <= value)` |
| ERC20/m0063 | ROR | Token._burn | `if (fromBalance < value)` | `if (fromBalance != value)` |
| ERC20/m0069 | AOR | Token._burn | `balanceOf[from] = fromBalance - value;` | `balanceOf[from] = fromBalance % value;` |
| ERC20/m0070 | SDL | Token._burn | `totalSupply -= value;` | `` |
| ERC20/m0071 | AOR | Token._burn | `totalSupply -= value;` | `totalSupply += value;` |
| ERC20/m0076 | SDL | Token.constructor | `balanceOf[msg.sender] = initialSupply;` | `` |
