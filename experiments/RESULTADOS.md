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
| `BankTest[IBank=Bank]` | 10/10 ok · 1.9 s | 10/10 ok · 89.5 s | 10/10 ok · 33.1 s | 10/10 ok · 6.5 s |
| `BankTest[IBank=BankOpenFees]` | 10/10 · 0.01 s · 10 ch · 1 p | 10/10 · 0.02 s · — ch · 1 p | 10/10 · 0.01 s · — ch · 1 p | 10/10 · 0.00 s · 14 ch · 1 p |
| `BankTest[IBank=BankReentrant]` | 10/10 · 0.09 s · 5624 ch · 3 p | 10/10 · 2.1 s · — ch · 3 p | 10/10 · 0.61 s · — ch · 3 p | 10/10 · 0.18 s · 3204 ch · 3 p |
| `BankTest[IBank=BankUnchecked]` | 10/10 · 0.02 s · 594 ch · 2 p | 10/10 · 0.49 s · — ch · 2 p | 10/10 · 0.03 s · — ch · 2 p | 10/10 · 0.02 s · 263 ch · 2 p |
| `BlackJackTest[IBlackJack=BlackJack]` | 10/10 ok · 5.3 s | 10/10 ok · 282 s | 10/10 ok · 88.6 s | 10/10 ok · 9.4 s |
| `BlackJackTest[IBlackJack=BlackJackBlockRandom]` | 10/10 · 0.03 s · 156 ch · 1 p | 10/10 · 0.61 s · — ch · 1 p | 10/10 · 0.04 s · — ch · 1 p | 10/10 · 0.10 s · 1324 ch · 1 p |
| `BlackJackTest[IBlackJack=BlackJackNoAccessControl]` | 10/10 · 1.4 s · 31014 ch · 2 p | 8/10 · 55.4 s · — ch · 2 p | 10/10 · 3.9 s · — ch · 2 p | 10/10 · 0.36 s · 4548 ch · 3 p |
| `BlackJackTest[IBlackJack=BlackJackReentrant]` | 9/10 · 1.8 s · 40182 ch · 2 p | 10/10 · 19.5 s · — ch · 2 p | 10/10 · 4.2 s · — ch · 3 p | 5/10 · 1.4 s · 18034 ch · 3 p |
| `BlackJackTest[IBlackJack=BlackJackUnchecked]` | 10/10 · 0.06 s · 982 ch · 1 p | 10/10 · 2.8 s · — ch · 1 p | 10/10 · 0.58 s · — ch · 1 p | 10/10 · 2.5 s · 29808 ch · 1 p |
| `TokenTest[IERC20=Token]` | 10/10 ok · 2.2 s | 10/10 ok · 112 s | 10/10 ok · 39.1 s | 10/10 ok · 5.8 s |
| `TokenTest[IERC20=TokenInfiniteAllowance]` | 10/10 · 0.73 s · 37738 ch · 2 p | 0/10 · — s · — ch · — p | 7/10 · 8.2 s · — ch · 2 p | 8/10 · 1.2 s · 25372 ch · 2 p |
| `TokenTest[IERC20=TokenOpenBurn]` | 10/10 · 0.02 s · 325 ch · 1 p | 10/10 · 4.1 s · — ch · 1 p | 10/10 · 0.32 s · — ch · 1 p | 10/10 · 0.03 s · 292 ch · 1 p |
| `TokenTest[IERC20=TokenSelfTransfer]` | 10/10 · 0.02 s · 237 ch · 1 p | 9/10 · 8.4 s · — ch · 1 p | 10/10 · 0.94 s · — ch · 1 p | 10/10 · 0.09 s · 1500 ch · 1 p |
| `TokenTest[IERC20=TokenUnchecked]` | 10/10 · 0.17 s · 8342 ch · 2 p | 10/10 · 7.7 s · — ch · 2 p | 10/10 · 0.42 s · — ch · 2 p | 10/10 · 0.09 s · 1346 ch · 2 p |
| `VaultTest[IERC4626=Vault]` | 10/10 ok · 3.1 s | 10/10 ok · 121 s | 10/10 ok · 45.1 s | 10/10 ok · 6.3 s |
| `VaultTest[IERC4626=VaultNoOffset]` | 10/10 · 0.02 s · 270 ch · 1 p | 7/10 · 46.1 s · — ch · 1 p | 10/10 · 7.7 s · — ch · 1 p | 7/10 · 1.3 s · 24717 ch · 1 p |
| `VaultTest[IERC4626=VaultOpenRedeem]` | 10/10 · 1.2 s · 41492 ch · 2 p | 3/10 · 35.6 s · — ch · 2 p | 8/10 · 13.1 s · — ch · 2 p | 10/10 · 0.07 s · 953 ch · 2 p |
| `VaultTest[IERC4626=VaultWithdrawRoundsDown]` | 10/10 · 0.49 s · 15147 ch · 2 p | 4/10 · 62.5 s · — ch · 2 p | 10/10 · 9.3 s · — ch · 2 p | 10/10 · 0.39 s · 6340 ch · 2 p |

## Mutantes

Mutantes mortos (a campanha da versão correta falha) sobre os mutantes executados, por estudo e
por ferramenta, com uma semente. "Alguma" conta os mortos por pelo menos uma ferramenta;
"só ela" conta os que só aquela ferramenta matou.

| Estudo | Mutantes | solpbt | echidna | medusa | foundry | Alguma |
|---|---|---|---|---|---|---|
| Bank | 56 | 16/56 (29%) · só ela: 0 | 16/56 (29%) · só ela: 0 | 16/56 (29%) · só ela: 0 | 14/56 (25%) · só ela: 0 | 16 (29%) |
| ERC20 | 76 | 30/76 (39%) · só ela: 0 | 23/76 (30%) · só ela: 0 | 30/76 (39%) · só ela: 0 | 30/76 (39%) · só ela: 0 | 30 (39%) |
| BlackJack | 100 | 13/100 (13%) · só ela: 0 | 11/100 (11%) · só ela: 0 | 14/100 (14%) · só ela: 1 | 12/100 (12%) · só ela: 0 | 14 (14%) |
| ERC4626 | 100 | 42/100 (42%) · só ela: 0 | 35/100 (35%) · só ela: 0 | 44/100 (44%) · só ela: 3 | 44/100 (44%) · só ela: 1 | 47 (47%) |
| Total | 332 | 101/332 (30%) · só ela: 0 | 85/332 (26%) · só ela: 0 | 104/332 (31%) · só ela: 4 | 100/332 (30%) · só ela: 1 | 107 (32%) |

Tempo mediano por mutante (s), mortos e vivos:

| Ferramenta | Mortos | Vivos |
|---|---|---|
| solpbt | 0.03 | 3.1 |
| echidna | 0.36 | 130 |
| medusa | 0.15 | 45.1 |
| foundry | 0.01 | 7.1 |

Por operador (mortos por alguma ferramenta / total):

| Operador | solpbt | echidna | medusa | foundry | Alguma |
|---|---|---|---|---|---|
| AOR | 47/126 | 40/126 | 49/126 | 47/126 | 50/126 |
| LIT | 9/39 | 8/39 | 9/39 | 9/39 | 9/39 |
| LOR | 1/1 | 1/1 | 1/1 | 1/1 | 1/1 |
| NEG | 5/16 | 5/16 | 5/16 | 5/16 | 5/16 |
| ROR | 17/85 | 12/85 | 17/85 | 17/85 | 19/85 |
| SDL | 22/65 | 19/65 | 23/65 | 21/65 | 23/65 |

### Mutantes vivos em todas as ferramentas

| Mutante | Operador | Lugar | Original | Mutante |
|---|---|---|---|---|
| Bank/m0001 | LIT | Bank.FEE_BPS | `uint256 public constant FEE_BPS = 100;` | `uint256 public constant FEE_BPS = 0;` |
| Bank/m0002 | LIT | Bank.FEE_BPS | `uint256 public constant FEE_BPS = 100;` | `uint256 public constant FEE_BPS = 101;` |
| Bank/m0003 | NEG | Bank.deposit | `if (!isHolder[msg.sender]) {` | `if (isHolder[msg.sender]) {` |
| Bank/m0006 | SDL | Bank.deposit | `holders.push(msg.sender);` | `` |
| Bank/m0007 | SDL | Bank.deposit | `balances[msg.sender] += msg.value;` | `` |
| Bank/m0008 | AOR | Bank.deposit | `balances[msg.sender] += msg.value;` | `balances[msg.sender] -= msg.value;` |
| Bank/m0009 | AOR | Bank.deposit | `balances[msg.sender] += msg.value;` | `balances[msg.sender] *= msg.value;` |
| Bank/m0010 | AOR | Bank.deposit | `balances[msg.sender] += msg.value;` | `balances[msg.sender] /= msg.value;` |
| Bank/m0011 | AOR | Bank.deposit | `balances[msg.sender] += msg.value;` | `balances[msg.sender] %= msg.value;` |
| Bank/m0012 | NEG | Bank.withdraw | `if (balance < amount)` | `if (!(balance < amount))` |
| Bank/m0013 | ROR | Bank.withdraw | `if (balance < amount)` | `if (balance <= amount)` |
| Bank/m0014 | ROR | Bank.withdraw | `if (balance < amount)` | `if (balance > amount)` |
| Bank/m0015 | ROR | Bank.withdraw | `if (balance < amount)` | `if (balance >= amount)` |
| Bank/m0016 | ROR | Bank.withdraw | `if (balance < amount)` | `if (balance == amount)` |
| Bank/m0017 | ROR | Bank.withdraw | `if (balance < amount)` | `if (balance != amount)` |
| Bank/m0018 | SDL | Bank.withdraw | `if (balance < amount) revert InsufficientBalance(balance, amount);` | `if (balance < amount) {}` |
| Bank/m0023 | AOR | Bank.withdraw | `balances[msg.sender] = balance - amount;` | `balances[msg.sender] = balance % amount;` |
| Bank/m0024 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount * FEE_BPS + 10000;` |
| Bank/m0025 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount * FEE_BPS - 10000;` |
| Bank/m0026 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount * FEE_BPS * 10000;` |
| Bank/m0027 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount * FEE_BPS % 10000;` |
| Bank/m0028 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = (amount + FEE_BPS) / 10000;` |
| Bank/m0029 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = (amount - FEE_BPS) / 10000;` |
| Bank/m0030 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount / FEE_BPS / 10000;` |
| Bank/m0031 | AOR | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount % FEE_BPS / 10000;` |
| Bank/m0032 | LIT | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount * FEE_BPS / 0;` |
| Bank/m0033 | LIT | Bank.withdraw | `uint256 fee = amount * FEE_BPS / 10000;` | `uint256 fee = amount * FEE_BPS / 10001;` |
| Bank/m0034 | SDL | Bank.withdraw | `fees += fee;` | `` |
| Bank/m0035 | AOR | Bank.withdraw | `fees += fee;` | `fees -= fee;` |
| Bank/m0036 | AOR | Bank.withdraw | `fees += fee;` | `fees *= fee;` |
| Bank/m0037 | AOR | Bank.withdraw | `fees += fee;` | `fees /= fee;` |
| Bank/m0038 | AOR | Bank.withdraw | `fees += fee;` | `fees %= fee;` |
| Bank/m0042 | AOR | Bank.withdraw | `(bool ok, ) = msg.sender.call{value: amount - fee}("");` | `(bool ok, ) = msg.sender.call{value: amount % fee}("");` |
| Bank/m0043 | NEG | Bank.withdraw | `if (!ok)` | `if (ok)` |
| Bank/m0044 | SDL | Bank.withdraw | `if (!ok) revert TransferFailed();` | `if (!ok) {}` |
| Bank/m0048 | ROR | Bank.collectFees | `if (msg.sender != owner)` | `if (msg.sender > owner)` |
| Bank/m0049 | ROR | Bank.collectFees | `if (msg.sender != owner)` | `if (msg.sender >= owner)` |
| Bank/m0054 | NEG | Bank.collectFees | `if (!ok)` | `if (ok)` |
| Bank/m0055 | SDL | Bank.collectFees | `if (!ok) revert TransferFailed();` | `if (!ok) {}` |
| Bank/m0056 | SDL | Bank.constructor | `constructor() { owner = msg.sender; }` | `constructor() {}` |
| BlackJack/m0005 | ROR | BlackJack.open | `require(msg.value > 0, "no bankroll");` | `require(msg.value < 0, "no bankroll");` |
| BlackJack/m0007 | ROR | BlackJack.open | `require(msg.value > 0, "no bankroll");` | `require(msg.value >= 0, "no bankroll");` |
| BlackJack/m0008 | ROR | BlackJack.open | `require(msg.value > 0, "no bankroll");` | `require(msg.value == 0, "no bankroll");` |
| BlackJack/m0015 | AOR | BlackJack.open | `tableCount += 1;` | `tableCount /= 1;` |
| BlackJack/m0024 | ROR | BlackJack.join | `if (t.banker == address(0) \|\| t.phase != Phase.Open)` | `if (t.banker < address(0) \|\| t.phase != Phase.Open)` |
| BlackJack/m0027 | ROR | BlackJack.join | `if (t.banker == address(0) \|\| t.phase != Phase.Open)` | `if (t.banker >= address(0) \|\| t.phase != Phase.Open)` |
| BlackJack/m0034 | ROR | BlackJack.join | `if (t.banker == address(0) \|\| t.phase != Phase.Open)` | `if (t.banker == address(0) \|\| t.phase == Phase.Open)` |
| BlackJack/m0043 | LIT | BlackJack.join | `if (msg.value == 0 \|\| msg.value + msg.value / 2 > t.bankroll)` | `if (msg.value == 1 \|\| msg.value + msg.value / 2 > t.bankroll)` |
| BlackJack/m0048 | ROR | BlackJack.join | `if (msg.value == 0 \|\| msg.value + msg.value / 2 > t.bankroll)` | `if (msg.value == 0 \|\| msg.value + msg.value / 2 != t.bankroll)` |
| BlackJack/m0057 | LIT | BlackJack.join | `if (msg.value == 0 \|\| msg.value + msg.value / 2 > t.bankroll)` | `if (msg.value == 0 \|\| msg.value + msg.value / 0 > t.bankroll)` |
| BlackJack/m0063 | SDL | BlackJack.join | `t.deadline = block.timestamp + TIMEOUT;` | `` |
| BlackJack/m0064 | AOR | BlackJack.join | `t.deadline = block.timestamp + TIMEOUT;` | `t.deadline = block.timestamp - TIMEOUT;` |
| BlackJack/m0066 | AOR | BlackJack.join | `t.deadline = block.timestamp + TIMEOUT;` | `t.deadline = block.timestamp / TIMEOUT;` |
| BlackJack/m0074 | ROR | BlackJack.reveal | `if (t.phase != Phase.Joined)` | `if (t.phase == Phase.Joined)` |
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
| ERC4626/m0001 | LIT | Vault.convertToShares | `return toShares(assets, false);` | `return toShares(assets, true);` |
| ERC4626/m0002 | LIT | Vault.convertToAssets | `return toAssets(shares, false);` | `return toAssets(shares, true);` |
| ERC4626/m0003 | LIT | Vault.previewDeposit | `return toShares(assets, false);` | `return toShares(assets, true);` |
| ERC4626/m0007 | SDL | Vault.deposit | `shares = previewDeposit(assets);` | `` |
| ERC4626/m0009 | SDL | Vault.deposit | `mintShares(receiver, shares);` | `` |
| ERC4626/m0014 | SDL | Vault.withdraw | `spendAllowance(owner, shares);` | `` |
| ERC4626/m0016 | SDL | Vault.withdraw | `push(receiver, assets);` | `` |
| ERC4626/m0020 | SDL | Vault.redeem | `push(receiver, assets);` | `` |
| ERC4626/m0021 | SDL | Vault.approve | `allowance[msg.sender][spender] = shares;` | `` |
| ERC4626/m0022 | LIT | Vault.approve | `return true;` | `return false;` |
| ERC4626/m0024 | AOR | Vault.transfer | `balanceOf[msg.sender] -= shares;` | `balanceOf[msg.sender] += shares;` |
| ERC4626/m0026 | AOR | Vault.transfer | `balanceOf[msg.sender] -= shares;` | `balanceOf[msg.sender] /= shares;` |
| ERC4626/m0027 | AOR | Vault.transfer | `balanceOf[msg.sender] -= shares;` | `balanceOf[msg.sender] %= shares;` |
| ERC4626/m0028 | SDL | Vault.transfer | `balanceOf[to] += shares;` | `` |
| ERC4626/m0030 | AOR | Vault.transfer | `balanceOf[to] += shares;` | `balanceOf[to] *= shares;` |
| ERC4626/m0031 | AOR | Vault.transfer | `balanceOf[to] += shares;` | `balanceOf[to] /= shares;` |
| ERC4626/m0033 | LIT | Vault.transfer | `return true;` | `return false;` |
| ERC4626/m0034 | SDL | Vault.transferFrom | `spendAllowance(from, shares);` | `` |
| ERC4626/m0035 | SDL | Vault.transferFrom | `balanceOf[from] -= shares;` | `` |
| ERC4626/m0037 | AOR | Vault.transferFrom | `balanceOf[from] -= shares;` | `balanceOf[from] *= shares;` |
| ERC4626/m0040 | SDL | Vault.transferFrom | `balanceOf[to] += shares;` | `` |
| ERC4626/m0041 | AOR | Vault.transferFrom | `balanceOf[to] += shares;` | `balanceOf[to] -= shares;` |
| ERC4626/m0043 | AOR | Vault.transferFrom | `balanceOf[to] += shares;` | `balanceOf[to] /= shares;` |
| ERC4626/m0044 | AOR | Vault.transferFrom | `balanceOf[to] += shares;` | `balanceOf[to] %= shares;` |
| ERC4626/m0045 | LIT | Vault.transferFrom | `return true;` | `return false;` |
| ERC4626/m0046 | AOR | Vault.toShares | `return mulDiv(assets, totalSupply + 1, totalAssets() + 1, up);` | `return mulDiv(assets, totalSupply - 1, totalAssets() + 1, up);` |
| ERC4626/m0053 | AOR | Vault.toShares | `return mulDiv(assets, totalSupply + 1, totalAssets() + 1, up);` | `return mulDiv(assets, totalSupply + 1, totalAssets() * 1, up);` |
| ERC4626/m0054 | AOR | Vault.toShares | `return mulDiv(assets, totalSupply + 1, totalAssets() + 1, up);` | `return mulDiv(assets, totalSupply + 1, totalAssets() / 1, up);` |
| ERC4626/m0056 | LIT | Vault.toShares | `return mulDiv(assets, totalSupply + 1, totalAssets() + 1, up);` | `return mulDiv(assets, totalSupply + 1, totalAssets() + 0, up);` |
| ERC4626/m0057 | LIT | Vault.toShares | `return mulDiv(assets, totalSupply + 1, totalAssets() + 1, up);` | `return mulDiv(assets, totalSupply + 1, totalAssets() + 2, up);` |
| ERC4626/m0086 | ROR | Vault.mulDiv | `return z / d + (up && z % d != 0 ? 1 : 0);` | `return z / d + (up && z % d >= 0 ? 1 : 0);` |
| ERC4626/m0094 | LIT | Vault.mulDiv | `return z / d + (up && z % d != 0 ? 1 : 0);` | `return z / d + (up && z % d != 0 ? 2 : 0);` |
| ERC4626/m0104 | ROR | Vault.spendAllowance | `if (allowed < shares)` | `if (allowed > shares)` |
| ERC4626/m0105 | ROR | Vault.spendAllowance | `if (allowed < shares)` | `if (allowed >= shares)` |
| ERC4626/m0107 | ROR | Vault.spendAllowance | `if (allowed < shares)` | `if (allowed != shares)` |
| ERC4626/m0108 | SDL | Vault.spendAllowance | `if (allowed < shares) revert InsufficientAllowance(owner, msg.sender, allowed, shares);` | `if (allowed < shares) {}` |
| ERC4626/m0109 | SDL | Vault.spendAllowance | `allowance[owner][msg.sender] = allowed - shares;` | `` |
| ERC4626/m0110 | AOR | Vault.spendAllowance | `allowance[owner][msg.sender] = allowed - shares;` | `allowance[owner][msg.sender] = allowed + shares;` |
| ERC4626/m0112 | AOR | Vault.spendAllowance | `allowance[owner][msg.sender] = allowed - shares;` | `allowance[owner][msg.sender] = allowed / shares;` |
| ERC4626/m0113 | AOR | Vault.spendAllowance | `allowance[owner][msg.sender] = allowed - shares;` | `allowance[owner][msg.sender] = allowed % shares;` |
| ERC4626/m0114 | SDL | Vault.mintShares | `totalSupply += shares;` | `` |
| ERC4626/m0117 | AOR | Vault.mintShares | `totalSupply += shares;` | `totalSupply /= shares;` |
| ERC4626/m0118 | AOR | Vault.mintShares | `totalSupply += shares;` | `totalSupply %= shares;` |
| ERC4626/m0119 | SDL | Vault.mintShares | `balanceOf[receiver] += shares;` | `` |
| ERC4626/m0120 | AOR | Vault.mintShares | `balanceOf[receiver] += shares;` | `balanceOf[receiver] -= shares;` |
| ERC4626/m0121 | AOR | Vault.mintShares | `balanceOf[receiver] += shares;` | `balanceOf[receiver] *= shares;` |
| ERC4626/m0122 | AOR | Vault.mintShares | `balanceOf[receiver] += shares;` | `balanceOf[receiver] /= shares;` |
| ERC4626/m0129 | SDL | Vault.burnShares | `totalSupply -= shares;` | `` |
| ERC4626/m0130 | AOR | Vault.burnShares | `totalSupply -= shares;` | `totalSupply += shares;` |
| ERC4626/m0132 | AOR | Vault.burnShares | `totalSupply -= shares;` | `totalSupply /= shares;` |
| ERC4626/m0133 | AOR | Vault.burnShares | `totalSupply -= shares;` | `totalSupply %= shares;` |
| ERC4626/m0135 | SDL | Vault.pull | `if (!ok) revert TransferFailed();` | `if (!ok) {}` |
| ERC4626/m0136 | NEG | Vault.push | `if (!ok)` | `if (ok)` |
