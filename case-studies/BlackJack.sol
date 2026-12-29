// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Estudo de caso da F11b (D8): vinte-e-um entre uma banca e um jogador, escrito do zero no
/// subconjunto MiniSol. A versão correta sorteia as cartas com commit-reveal; as variantes têm,
/// cada uma, um defeito conhecido. O contrato de teste BlackJackTest recebe a mesa pelo
/// construtor (interface IBlackJack), e a CLI roda uma campanha para cada implementação:
///
///   boitata test case-studies/BlackJack.sol
///
/// Regras (as essenciais do cassino): baralho infinito sorteado do hash, ás vale 1 ou 11,
/// figuras valem 10; o jogador pede (hit) ou para (stand); a banca compra até 17 e para no 17
/// macio; vinte-e-um nas duas primeiras cartas (natural) paga 3:2, vitória paga 1:1, empate
/// devolve a aposta. Sem divisão, dobra nem seguro.
///
/// Sorteio: a banca abre a mesa com o hash de uma semente secreta e o bankroll; o jogador
/// entra com a aposta e uma semente pública; a banca revela a semente, e o baralho sai do hash
/// das duas. A banca sabe o resultado antes de revelar e pode se recusar: depois de TIMEOUT,
/// qualquer um encerra a mesa e o jogador recebe o maior prêmio possível (o natural). Um
/// jogador parado também perde a vez depois de TIMEOUT: a banca joga como se ele tivesse parado.
/// Os pagamentos ficam em créditos, sacados com withdraw (pull payment).

interface IBlackJack {
    function open(bytes32 commitment) external payable returns (uint256);
    function join(uint256 id, bytes32 playerSeed) external payable;
    function reveal(uint256 id, bytes32 houseSeed) external;
    function hit(uint256 id) external;
    function stand(uint256 id) external;
    function claimTimeout(uint256 id) external;
    function cancel(uint256 id) external;
    function withdraw() external;
    function credits(address account) external view returns (uint256);
    function tableCount() external view returns (uint256);
    function escrow(uint256 id) external view returns (uint256);
    function stake(uint256 id) external view returns (uint256);
    function deckSeed(uint256 id) external view returns (bytes32);
    function playerCards(uint256 id) external view returns (uint256);
}

/// Versão correta.
contract BlackJack {
    enum Phase { Open, Joined, Dealt, Settled }

    struct Table {
        address banker;
        address player;
        bytes32 commitment;
        bytes32 playerSeed;
        bytes32 seed;
        uint256 bankroll;
        uint256 bet;
        uint256 deadline;
        uint256 next;
        uint8 playerTotal;
        uint8 playerAces;
        uint8 playerCount;
        uint8 dealerTotal;
        uint8 dealerAces;
        Phase phase;
    }

    uint256 public constant TIMEOUT = 1 hours;

    uint256 public tableCount;
    mapping(uint256 => Table) internal tables;
    mapping(address => uint256) public credits;

    event Opened(uint256 indexed id, address indexed banker, uint256 bankroll);
    event Joined(uint256 indexed id, address indexed player, uint256 bet);
    event Settled(uint256 indexed id, uint256 playerPayout, uint256 bankerPayout);

    error WrongPhase(uint256 id);
    error NotBanker(uint256 id);
    error NotPlayer(uint256 id);
    error BadReveal(uint256 id);
    error BetNotCovered(uint256 bet, uint256 bankroll);
    error TooEarly(uint256 deadline);
    error NothingToWithdraw();
    error TransferFailed();

    function open(bytes32 commitment) external payable returns (uint256 id) {
        require(msg.value > 0, "no bankroll");
        id = tableCount;
        tableCount += 1;
        Table storage t = tables[id];
        t.banker = msg.sender;
        t.commitment = commitment;
        t.bankroll = msg.value;
        emit Opened(id, msg.sender, msg.value);
    }

    function join(uint256 id, bytes32 playerSeed) external payable {
        Table storage t = tables[id];
        if (t.banker == address(0) || t.phase != Phase.Open) revert WrongPhase(id);
        // A banca cobre o maior prêmio: o natural, que paga 3:2.
        if (msg.value == 0 || msg.value + msg.value / 2 > t.bankroll) revert BetNotCovered(msg.value, t.bankroll);
        t.player = msg.sender;
        t.bet = msg.value;
        t.playerSeed = playerSeed;
        t.deadline = block.timestamp + TIMEOUT;
        t.phase = Phase.Joined;
        emit Joined(id, msg.sender, msg.value);
    }

    function reveal(uint256 id, bytes32 houseSeed) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Joined) revert WrongPhase(id);
        if (keccak256(abi.encode(houseSeed)) != t.commitment) revert BadReveal(id);
        deal(id, keccak256(abi.encode(houseSeed, t.playerSeed)));
    }

    function hit(uint256 id) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Dealt) revert WrongPhase(id);
        if (msg.sender != t.player) revert NotPlayer(id);
        drawPlayer(t);
        t.deadline = block.timestamp + TIMEOUT;
        if (t.playerTotal > 21) {
            settle(id, 0);
        }
    }

    function stand(uint256 id) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Dealt) revert WrongPhase(id);
        if (msg.sender != t.player) revert NotPlayer(id);
        finish(id);
    }

    function claimTimeout(uint256 id) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Joined && t.phase != Phase.Dealt) revert WrongPhase(id);
        if (block.timestamp <= t.deadline) revert TooEarly(t.deadline);
        if (t.phase == Phase.Joined) {
            settle(id, t.bet + t.bet + t.bet / 2);
        } else {
            finish(id);
        }
    }

    function cancel(uint256 id) external {
        Table storage t = tables[id];
        if (t.banker == address(0) || t.phase != Phase.Open) revert WrongPhase(id);
        if (msg.sender != t.banker) revert NotBanker(id);
        settle(id, 0);
    }

    function withdraw() external {
        uint256 amount = credits[msg.sender];
        if (amount == 0) revert NothingToWithdraw();
        credits[msg.sender] = 0;
        (bool ok, ) = msg.sender.call{value: amount}("");
        if (!ok) revert TransferFailed();
    }

    function escrow(uint256 id) external view returns (uint256) {
        return tables[id].bankroll + tables[id].bet;
    }

    function stake(uint256 id) external view returns (uint256) {
        return tables[id].bet;
    }

    function deckSeed(uint256 id) external view returns (bytes32) {
        return tables[id].seed;
    }

    function playerCards(uint256 id) external view returns (uint256) {
        return tables[id].playerCount;
    }

    /// Distribui as duas cartas de cada um; um natural encerra a mão.
    function deal(uint256 id, bytes32 seed) internal {
        Table storage t = tables[id];
        t.seed = seed;
        t.deadline = block.timestamp + TIMEOUT;
        t.phase = Phase.Dealt;
        drawPlayer(t);
        drawPlayer(t);
        drawDealer(t);
        drawDealer(t);
        bool playerNatural = handValue(t.playerTotal, t.playerAces) == 21;
        bool dealerNatural = handValue(t.dealerTotal, t.dealerAces) == 21;
        if (playerNatural && dealerNatural) {
            settle(id, t.bet);
        } else if (playerNatural) {
            settle(id, t.bet + t.bet + t.bet / 2);
        } else if (dealerNatural) {
            settle(id, 0);
        }
    }

    /// A banca compra até 17 e compara as mãos.
    function finish(uint256 id) internal {
        Table storage t = tables[id];
        while (handValue(t.dealerTotal, t.dealerAces) < 17) {
            drawDealer(t);
        }
        uint8 p = handValue(t.playerTotal, t.playerAces);
        uint8 d = handValue(t.dealerTotal, t.dealerAces);
        if (d > 21 || p > d) {
            settle(id, t.bet + t.bet);
        } else if (p == d) {
            settle(id, t.bet);
        } else {
            settle(id, 0);
        }
    }

    /// Paga o jogador e devolve o resto do pote à banca.
    function settle(uint256 id, uint256 playerPayout) internal {
        Table storage t = tables[id];
        uint256 bankerPayout = t.bankroll + t.bet - playerPayout;
        credits[t.player] += playerPayout;
        credits[t.banker] += bankerPayout;
        t.bankroll = 0;
        t.bet = 0;
        t.phase = Phase.Settled;
        emit Settled(id, playerPayout, bankerPayout);
    }

    function drawPlayer(Table storage t) internal {
        uint8 c = card(t.seed, t.next);
        t.next += 1;
        t.playerTotal += c;
        t.playerCount += 1;
        if (c == 1) {
            t.playerAces += 1;
        }
    }

    function drawDealer(Table storage t) internal {
        uint8 c = card(t.seed, t.next);
        t.next += 1;
        t.dealerTotal += c;
        if (c == 1) {
            t.dealerAces += 1;
        }
    }

    /// A carta i do baralho: 1 (ás) a 10, com as figuras valendo 10.
    function card(bytes32 seed, uint256 i) internal pure returns (uint8) {
        uint256 r = uint256(keccak256(abi.encode(seed, i))) % 13 + 1;
        return r > 10 ? 10 : uint8(r);
    }

    /// O valor da mão: um ás vale 11 se não estourar.
    function handValue(uint8 total, uint8 aces) internal pure returns (uint8) {
        if (aces > 0 && total <= 11) {
            return total + 10;
        }
        return total;
    }
}

/// Variante com aleatoriedade do bloco: sem a segunda etapa do commit-reveal, as cartas saem
/// de block.timestamp e block.prevrandao na entrada do jogador. Quem entra por um contrato
/// calcula o baralho na mesma transação e só aposta quando ganha.
contract BlackJackBlockRandom {
    enum Phase { Open, Joined, Dealt, Settled }

    struct Table {
        address banker;
        address player;
        bytes32 commitment;
        bytes32 playerSeed;
        bytes32 seed;
        uint256 bankroll;
        uint256 bet;
        uint256 deadline;
        uint256 next;
        uint8 playerTotal;
        uint8 playerAces;
        uint8 playerCount;
        uint8 dealerTotal;
        uint8 dealerAces;
        Phase phase;
    }

    uint256 public constant TIMEOUT = 1 hours;

    uint256 public tableCount;
    mapping(uint256 => Table) internal tables;
    mapping(address => uint256) public credits;

    event Opened(uint256 indexed id, address indexed banker, uint256 bankroll);
    event Joined(uint256 indexed id, address indexed player, uint256 bet);
    event Settled(uint256 indexed id, uint256 playerPayout, uint256 bankerPayout);

    error WrongPhase(uint256 id);
    error NotBanker(uint256 id);
    error NotPlayer(uint256 id);
    error BadReveal(uint256 id);
    error BetNotCovered(uint256 bet, uint256 bankroll);
    error TooEarly(uint256 deadline);
    error NothingToWithdraw();
    error TransferFailed();

    function open(bytes32 commitment) external payable returns (uint256 id) {
        require(msg.value > 0, "no bankroll");
        id = tableCount;
        tableCount += 1;
        Table storage t = tables[id];
        t.banker = msg.sender;
        t.commitment = commitment;
        t.bankroll = msg.value;
        emit Opened(id, msg.sender, msg.value);
    }

    function join(uint256 id, bytes32 playerSeed) external payable {
        Table storage t = tables[id];
        if (t.banker == address(0) || t.phase != Phase.Open) revert WrongPhase(id);
        // A banca cobre o maior prêmio: o natural, que paga 3:2.
        if (msg.value == 0 || msg.value + msg.value / 2 > t.bankroll) revert BetNotCovered(msg.value, t.bankroll);
        t.player = msg.sender;
        t.bet = msg.value;
        t.playerSeed = playerSeed;
        emit Joined(id, msg.sender, msg.value);
        // BUG: a semente sai do bloco, que o jogador conhece quando aposta.
        deal(id, keccak256(abi.encode(block.timestamp, block.prevrandao, msg.sender, id)));
    }

    function reveal(uint256 id, bytes32 houseSeed) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Joined) revert WrongPhase(id);
        if (keccak256(abi.encode(houseSeed)) != t.commitment) revert BadReveal(id);
        deal(id, keccak256(abi.encode(houseSeed, t.playerSeed)));
    }

    function hit(uint256 id) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Dealt) revert WrongPhase(id);
        if (msg.sender != t.player) revert NotPlayer(id);
        drawPlayer(t);
        t.deadline = block.timestamp + TIMEOUT;
        if (t.playerTotal > 21) {
            settle(id, 0);
        }
    }

    function stand(uint256 id) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Dealt) revert WrongPhase(id);
        if (msg.sender != t.player) revert NotPlayer(id);
        finish(id);
    }

    function claimTimeout(uint256 id) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Joined && t.phase != Phase.Dealt) revert WrongPhase(id);
        if (block.timestamp <= t.deadline) revert TooEarly(t.deadline);
        if (t.phase == Phase.Joined) {
            settle(id, t.bet + t.bet + t.bet / 2);
        } else {
            finish(id);
        }
    }

    function cancel(uint256 id) external {
        Table storage t = tables[id];
        if (t.banker == address(0) || t.phase != Phase.Open) revert WrongPhase(id);
        if (msg.sender != t.banker) revert NotBanker(id);
        settle(id, 0);
    }

    function withdraw() external {
        uint256 amount = credits[msg.sender];
        if (amount == 0) revert NothingToWithdraw();
        credits[msg.sender] = 0;
        (bool ok, ) = msg.sender.call{value: amount}("");
        if (!ok) revert TransferFailed();
    }

    function escrow(uint256 id) external view returns (uint256) {
        return tables[id].bankroll + tables[id].bet;
    }

    function stake(uint256 id) external view returns (uint256) {
        return tables[id].bet;
    }

    function deckSeed(uint256 id) external view returns (bytes32) {
        return tables[id].seed;
    }

    function playerCards(uint256 id) external view returns (uint256) {
        return tables[id].playerCount;
    }

    /// Distribui as duas cartas de cada um; um natural encerra a mão.
    function deal(uint256 id, bytes32 seed) internal {
        Table storage t = tables[id];
        t.seed = seed;
        t.deadline = block.timestamp + TIMEOUT;
        t.phase = Phase.Dealt;
        drawPlayer(t);
        drawPlayer(t);
        drawDealer(t);
        drawDealer(t);
        bool playerNatural = handValue(t.playerTotal, t.playerAces) == 21;
        bool dealerNatural = handValue(t.dealerTotal, t.dealerAces) == 21;
        if (playerNatural && dealerNatural) {
            settle(id, t.bet);
        } else if (playerNatural) {
            settle(id, t.bet + t.bet + t.bet / 2);
        } else if (dealerNatural) {
            settle(id, 0);
        }
    }

    /// A banca compra até 17 e compara as mãos.
    function finish(uint256 id) internal {
        Table storage t = tables[id];
        while (handValue(t.dealerTotal, t.dealerAces) < 17) {
            drawDealer(t);
        }
        uint8 p = handValue(t.playerTotal, t.playerAces);
        uint8 d = handValue(t.dealerTotal, t.dealerAces);
        if (d > 21 || p > d) {
            settle(id, t.bet + t.bet);
        } else if (p == d) {
            settle(id, t.bet);
        } else {
            settle(id, 0);
        }
    }

    /// Paga o jogador e devolve o resto do pote à banca.
    function settle(uint256 id, uint256 playerPayout) internal {
        Table storage t = tables[id];
        uint256 bankerPayout = t.bankroll + t.bet - playerPayout;
        credits[t.player] += playerPayout;
        credits[t.banker] += bankerPayout;
        t.bankroll = 0;
        t.bet = 0;
        t.phase = Phase.Settled;
        emit Settled(id, playerPayout, bankerPayout);
    }

    function drawPlayer(Table storage t) internal {
        uint8 c = card(t.seed, t.next);
        t.next += 1;
        t.playerTotal += c;
        t.playerCount += 1;
        if (c == 1) {
            t.playerAces += 1;
        }
    }

    function drawDealer(Table storage t) internal {
        uint8 c = card(t.seed, t.next);
        t.next += 1;
        t.dealerTotal += c;
        if (c == 1) {
            t.dealerAces += 1;
        }
    }

    /// A carta i do baralho: 1 (ás) a 10, com as figuras valendo 10.
    function card(bytes32 seed, uint256 i) internal pure returns (uint8) {
        uint256 r = uint256(keccak256(abi.encode(seed, i))) % 13 + 1;
        return r > 10 ? 10 : uint8(r);
    }

    /// O valor da mão: um ás vale 11 se não estourar.
    function handValue(uint8 total, uint8 aces) internal pure returns (uint8) {
        if (aces > 0 && total <= 11) {
            return total + 10;
        }
        return total;
    }
}

/// Variante com reentrância no pagamento: withdraw zera o crédito depois de enviar o ether, e
/// quem recebe reentra em withdraw e saca o mesmo crédito de novo.
contract BlackJackReentrant {
    enum Phase { Open, Joined, Dealt, Settled }

    struct Table {
        address banker;
        address player;
        bytes32 commitment;
        bytes32 playerSeed;
        bytes32 seed;
        uint256 bankroll;
        uint256 bet;
        uint256 deadline;
        uint256 next;
        uint8 playerTotal;
        uint8 playerAces;
        uint8 playerCount;
        uint8 dealerTotal;
        uint8 dealerAces;
        Phase phase;
    }

    uint256 public constant TIMEOUT = 1 hours;

    uint256 public tableCount;
    mapping(uint256 => Table) internal tables;
    mapping(address => uint256) public credits;

    event Opened(uint256 indexed id, address indexed banker, uint256 bankroll);
    event Joined(uint256 indexed id, address indexed player, uint256 bet);
    event Settled(uint256 indexed id, uint256 playerPayout, uint256 bankerPayout);

    error WrongPhase(uint256 id);
    error NotBanker(uint256 id);
    error NotPlayer(uint256 id);
    error BadReveal(uint256 id);
    error BetNotCovered(uint256 bet, uint256 bankroll);
    error TooEarly(uint256 deadline);
    error NothingToWithdraw();
    error TransferFailed();

    function open(bytes32 commitment) external payable returns (uint256 id) {
        require(msg.value > 0, "no bankroll");
        id = tableCount;
        tableCount += 1;
        Table storage t = tables[id];
        t.banker = msg.sender;
        t.commitment = commitment;
        t.bankroll = msg.value;
        emit Opened(id, msg.sender, msg.value);
    }

    function join(uint256 id, bytes32 playerSeed) external payable {
        Table storage t = tables[id];
        if (t.banker == address(0) || t.phase != Phase.Open) revert WrongPhase(id);
        // A banca cobre o maior prêmio: o natural, que paga 3:2.
        if (msg.value == 0 || msg.value + msg.value / 2 > t.bankroll) revert BetNotCovered(msg.value, t.bankroll);
        t.player = msg.sender;
        t.bet = msg.value;
        t.playerSeed = playerSeed;
        t.deadline = block.timestamp + TIMEOUT;
        t.phase = Phase.Joined;
        emit Joined(id, msg.sender, msg.value);
    }

    function reveal(uint256 id, bytes32 houseSeed) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Joined) revert WrongPhase(id);
        if (keccak256(abi.encode(houseSeed)) != t.commitment) revert BadReveal(id);
        deal(id, keccak256(abi.encode(houseSeed, t.playerSeed)));
    }

    function hit(uint256 id) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Dealt) revert WrongPhase(id);
        if (msg.sender != t.player) revert NotPlayer(id);
        drawPlayer(t);
        t.deadline = block.timestamp + TIMEOUT;
        if (t.playerTotal > 21) {
            settle(id, 0);
        }
    }

    function stand(uint256 id) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Dealt) revert WrongPhase(id);
        if (msg.sender != t.player) revert NotPlayer(id);
        finish(id);
    }

    function claimTimeout(uint256 id) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Joined && t.phase != Phase.Dealt) revert WrongPhase(id);
        if (block.timestamp <= t.deadline) revert TooEarly(t.deadline);
        if (t.phase == Phase.Joined) {
            settle(id, t.bet + t.bet + t.bet / 2);
        } else {
            finish(id);
        }
    }

    function cancel(uint256 id) external {
        Table storage t = tables[id];
        if (t.banker == address(0) || t.phase != Phase.Open) revert WrongPhase(id);
        if (msg.sender != t.banker) revert NotBanker(id);
        settle(id, 0);
    }

    function withdraw() external {
        uint256 amount = credits[msg.sender];
        if (amount == 0) revert NothingToWithdraw();
        (bool ok, ) = msg.sender.call{value: amount}("");
        if (!ok) revert TransferFailed();
        // BUG: zera o crédito depois da chamada externa.
        credits[msg.sender] = 0;
    }

    function escrow(uint256 id) external view returns (uint256) {
        return tables[id].bankroll + tables[id].bet;
    }

    function stake(uint256 id) external view returns (uint256) {
        return tables[id].bet;
    }

    function deckSeed(uint256 id) external view returns (bytes32) {
        return tables[id].seed;
    }

    function playerCards(uint256 id) external view returns (uint256) {
        return tables[id].playerCount;
    }

    /// Distribui as duas cartas de cada um; um natural encerra a mão.
    function deal(uint256 id, bytes32 seed) internal {
        Table storage t = tables[id];
        t.seed = seed;
        t.deadline = block.timestamp + TIMEOUT;
        t.phase = Phase.Dealt;
        drawPlayer(t);
        drawPlayer(t);
        drawDealer(t);
        drawDealer(t);
        bool playerNatural = handValue(t.playerTotal, t.playerAces) == 21;
        bool dealerNatural = handValue(t.dealerTotal, t.dealerAces) == 21;
        if (playerNatural && dealerNatural) {
            settle(id, t.bet);
        } else if (playerNatural) {
            settle(id, t.bet + t.bet + t.bet / 2);
        } else if (dealerNatural) {
            settle(id, 0);
        }
    }

    /// A banca compra até 17 e compara as mãos.
    function finish(uint256 id) internal {
        Table storage t = tables[id];
        while (handValue(t.dealerTotal, t.dealerAces) < 17) {
            drawDealer(t);
        }
        uint8 p = handValue(t.playerTotal, t.playerAces);
        uint8 d = handValue(t.dealerTotal, t.dealerAces);
        if (d > 21 || p > d) {
            settle(id, t.bet + t.bet);
        } else if (p == d) {
            settle(id, t.bet);
        } else {
            settle(id, 0);
        }
    }

    /// Paga o jogador e devolve o resto do pote à banca.
    function settle(uint256 id, uint256 playerPayout) internal {
        Table storage t = tables[id];
        uint256 bankerPayout = t.bankroll + t.bet - playerPayout;
        credits[t.player] += playerPayout;
        credits[t.banker] += bankerPayout;
        t.bankroll = 0;
        t.bet = 0;
        t.phase = Phase.Settled;
        emit Settled(id, playerPayout, bankerPayout);
    }

    function drawPlayer(Table storage t) internal {
        uint8 c = card(t.seed, t.next);
        t.next += 1;
        t.playerTotal += c;
        t.playerCount += 1;
        if (c == 1) {
            t.playerAces += 1;
        }
    }

    function drawDealer(Table storage t) internal {
        uint8 c = card(t.seed, t.next);
        t.next += 1;
        t.dealerTotal += c;
        if (c == 1) {
            t.dealerAces += 1;
        }
    }

    /// A carta i do baralho: 1 (ás) a 10, com as figuras valendo 10.
    function card(bytes32 seed, uint256 i) internal pure returns (uint8) {
        uint256 r = uint256(keccak256(abi.encode(seed, i))) % 13 + 1;
        return r > 10 ? 10 : uint8(r);
    }

    /// O valor da mão: um ás vale 11 se não estourar.
    function handValue(uint8 total, uint8 aces) internal pure returns (uint8) {
        if (aces > 0 && total <= 11) {
            return total + 10;
        }
        return total;
    }
}

/// Variante com overflow em unchecked: join só exige que a banca cubra a aposta, e settle
/// calcula o resto da banca sem conferência, supondo que o pote cobre qualquer prêmio. O natural
/// paga 3:2 e passa do pote quando a aposta é maior que 2/3 do bankroll: a subtração dá a volta
/// e a banca recebe um crédito enorme.
contract BlackJackUnchecked {
    enum Phase { Open, Joined, Dealt, Settled }

    struct Table {
        address banker;
        address player;
        bytes32 commitment;
        bytes32 playerSeed;
        bytes32 seed;
        uint256 bankroll;
        uint256 bet;
        uint256 deadline;
        uint256 next;
        uint8 playerTotal;
        uint8 playerAces;
        uint8 playerCount;
        uint8 dealerTotal;
        uint8 dealerAces;
        Phase phase;
    }

    uint256 public constant TIMEOUT = 1 hours;

    uint256 public tableCount;
    mapping(uint256 => Table) internal tables;
    mapping(address => uint256) public credits;

    event Opened(uint256 indexed id, address indexed banker, uint256 bankroll);
    event Joined(uint256 indexed id, address indexed player, uint256 bet);
    event Settled(uint256 indexed id, uint256 playerPayout, uint256 bankerPayout);

    error WrongPhase(uint256 id);
    error NotBanker(uint256 id);
    error NotPlayer(uint256 id);
    error BadReveal(uint256 id);
    error BetNotCovered(uint256 bet, uint256 bankroll);
    error TooEarly(uint256 deadline);
    error NothingToWithdraw();
    error TransferFailed();

    function open(bytes32 commitment) external payable returns (uint256 id) {
        require(msg.value > 0, "no bankroll");
        id = tableCount;
        tableCount += 1;
        Table storage t = tables[id];
        t.banker = msg.sender;
        t.commitment = commitment;
        t.bankroll = msg.value;
        emit Opened(id, msg.sender, msg.value);
    }

    function join(uint256 id, bytes32 playerSeed) external payable {
        Table storage t = tables[id];
        if (t.banker == address(0) || t.phase != Phase.Open) revert WrongPhase(id);
        // BUG: a banca cobre a aposta, mas não o natural, que paga 3:2.
        if (msg.value == 0 || msg.value > t.bankroll) revert BetNotCovered(msg.value, t.bankroll);
        t.player = msg.sender;
        t.bet = msg.value;
        t.playerSeed = playerSeed;
        t.deadline = block.timestamp + TIMEOUT;
        t.phase = Phase.Joined;
        emit Joined(id, msg.sender, msg.value);
    }

    function reveal(uint256 id, bytes32 houseSeed) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Joined) revert WrongPhase(id);
        if (keccak256(abi.encode(houseSeed)) != t.commitment) revert BadReveal(id);
        deal(id, keccak256(abi.encode(houseSeed, t.playerSeed)));
    }

    function hit(uint256 id) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Dealt) revert WrongPhase(id);
        if (msg.sender != t.player) revert NotPlayer(id);
        drawPlayer(t);
        t.deadline = block.timestamp + TIMEOUT;
        if (t.playerTotal > 21) {
            settle(id, 0);
        }
    }

    function stand(uint256 id) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Dealt) revert WrongPhase(id);
        if (msg.sender != t.player) revert NotPlayer(id);
        finish(id);
    }

    function claimTimeout(uint256 id) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Joined && t.phase != Phase.Dealt) revert WrongPhase(id);
        if (block.timestamp <= t.deadline) revert TooEarly(t.deadline);
        if (t.phase == Phase.Joined) {
            settle(id, t.bet + t.bet + t.bet / 2);
        } else {
            finish(id);
        }
    }

    function cancel(uint256 id) external {
        Table storage t = tables[id];
        if (t.banker == address(0) || t.phase != Phase.Open) revert WrongPhase(id);
        if (msg.sender != t.banker) revert NotBanker(id);
        settle(id, 0);
    }

    function withdraw() external {
        uint256 amount = credits[msg.sender];
        if (amount == 0) revert NothingToWithdraw();
        credits[msg.sender] = 0;
        (bool ok, ) = msg.sender.call{value: amount}("");
        if (!ok) revert TransferFailed();
    }

    function escrow(uint256 id) external view returns (uint256) {
        return tables[id].bankroll + tables[id].bet;
    }

    function stake(uint256 id) external view returns (uint256) {
        return tables[id].bet;
    }

    function deckSeed(uint256 id) external view returns (bytes32) {
        return tables[id].seed;
    }

    function playerCards(uint256 id) external view returns (uint256) {
        return tables[id].playerCount;
    }

    /// Distribui as duas cartas de cada um; um natural encerra a mão.
    function deal(uint256 id, bytes32 seed) internal {
        Table storage t = tables[id];
        t.seed = seed;
        t.deadline = block.timestamp + TIMEOUT;
        t.phase = Phase.Dealt;
        drawPlayer(t);
        drawPlayer(t);
        drawDealer(t);
        drawDealer(t);
        bool playerNatural = handValue(t.playerTotal, t.playerAces) == 21;
        bool dealerNatural = handValue(t.dealerTotal, t.dealerAces) == 21;
        if (playerNatural && dealerNatural) {
            settle(id, t.bet);
        } else if (playerNatural) {
            settle(id, t.bet + t.bet + t.bet / 2);
        } else if (dealerNatural) {
            settle(id, 0);
        }
    }

    /// A banca compra até 17 e compara as mãos.
    function finish(uint256 id) internal {
        Table storage t = tables[id];
        while (handValue(t.dealerTotal, t.dealerAces) < 17) {
            drawDealer(t);
        }
        uint8 p = handValue(t.playerTotal, t.playerAces);
        uint8 d = handValue(t.dealerTotal, t.dealerAces);
        if (d > 21 || p > d) {
            settle(id, t.bet + t.bet);
        } else if (p == d) {
            settle(id, t.bet);
        } else {
            settle(id, 0);
        }
    }

    /// Paga o jogador e devolve o resto do pote à banca.
    function settle(uint256 id, uint256 playerPayout) internal {
        Table storage t = tables[id];
        uint256 bankerPayout;
        // BUG: "join garante que o pote cobre o prêmio", o que não vale para o natural.
        unchecked {
            bankerPayout = t.bankroll + t.bet - playerPayout;
        }
        credits[t.player] += playerPayout;
        credits[t.banker] += bankerPayout;
        t.bankroll = 0;
        t.bet = 0;
        t.phase = Phase.Settled;
        emit Settled(id, playerPayout, bankerPayout);
    }

    function drawPlayer(Table storage t) internal {
        uint8 c = card(t.seed, t.next);
        t.next += 1;
        t.playerTotal += c;
        t.playerCount += 1;
        if (c == 1) {
            t.playerAces += 1;
        }
    }

    function drawDealer(Table storage t) internal {
        uint8 c = card(t.seed, t.next);
        t.next += 1;
        t.dealerTotal += c;
        if (c == 1) {
            t.dealerAces += 1;
        }
    }

    /// A carta i do baralho: 1 (ás) a 10, com as figuras valendo 10.
    function card(bytes32 seed, uint256 i) internal pure returns (uint8) {
        uint256 r = uint256(keccak256(abi.encode(seed, i))) % 13 + 1;
        return r > 10 ? 10 : uint8(r);
    }

    /// O valor da mão: um ás vale 11 se não estourar.
    function handValue(uint8 total, uint8 aces) internal pure returns (uint8) {
        if (aces > 0 && total <= 11) {
            return total + 10;
        }
        return total;
    }
}

/// Variante sem controle de acesso: hit não confere que quem pede a carta é o jogador da
/// mesa. Qualquer um compra cartas para a mão de outro e o faz estourar.
contract BlackJackNoAccessControl {
    enum Phase { Open, Joined, Dealt, Settled }

    struct Table {
        address banker;
        address player;
        bytes32 commitment;
        bytes32 playerSeed;
        bytes32 seed;
        uint256 bankroll;
        uint256 bet;
        uint256 deadline;
        uint256 next;
        uint8 playerTotal;
        uint8 playerAces;
        uint8 playerCount;
        uint8 dealerTotal;
        uint8 dealerAces;
        Phase phase;
    }

    uint256 public constant TIMEOUT = 1 hours;

    uint256 public tableCount;
    mapping(uint256 => Table) internal tables;
    mapping(address => uint256) public credits;

    event Opened(uint256 indexed id, address indexed banker, uint256 bankroll);
    event Joined(uint256 indexed id, address indexed player, uint256 bet);
    event Settled(uint256 indexed id, uint256 playerPayout, uint256 bankerPayout);

    error WrongPhase(uint256 id);
    error NotBanker(uint256 id);
    error NotPlayer(uint256 id);
    error BadReveal(uint256 id);
    error BetNotCovered(uint256 bet, uint256 bankroll);
    error TooEarly(uint256 deadline);
    error NothingToWithdraw();
    error TransferFailed();

    function open(bytes32 commitment) external payable returns (uint256 id) {
        require(msg.value > 0, "no bankroll");
        id = tableCount;
        tableCount += 1;
        Table storage t = tables[id];
        t.banker = msg.sender;
        t.commitment = commitment;
        t.bankroll = msg.value;
        emit Opened(id, msg.sender, msg.value);
    }

    function join(uint256 id, bytes32 playerSeed) external payable {
        Table storage t = tables[id];
        if (t.banker == address(0) || t.phase != Phase.Open) revert WrongPhase(id);
        // A banca cobre o maior prêmio: o natural, que paga 3:2.
        if (msg.value == 0 || msg.value + msg.value / 2 > t.bankroll) revert BetNotCovered(msg.value, t.bankroll);
        t.player = msg.sender;
        t.bet = msg.value;
        t.playerSeed = playerSeed;
        t.deadline = block.timestamp + TIMEOUT;
        t.phase = Phase.Joined;
        emit Joined(id, msg.sender, msg.value);
    }

    function reveal(uint256 id, bytes32 houseSeed) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Joined) revert WrongPhase(id);
        if (keccak256(abi.encode(houseSeed)) != t.commitment) revert BadReveal(id);
        deal(id, keccak256(abi.encode(houseSeed, t.playerSeed)));
    }

    function hit(uint256 id) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Dealt) revert WrongPhase(id);
        // BUG: falta conferir que msg.sender é o jogador.
        drawPlayer(t);
        t.deadline = block.timestamp + TIMEOUT;
        if (t.playerTotal > 21) {
            settle(id, 0);
        }
    }

    function stand(uint256 id) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Dealt) revert WrongPhase(id);
        if (msg.sender != t.player) revert NotPlayer(id);
        finish(id);
    }

    function claimTimeout(uint256 id) external {
        Table storage t = tables[id];
        if (t.phase != Phase.Joined && t.phase != Phase.Dealt) revert WrongPhase(id);
        if (block.timestamp <= t.deadline) revert TooEarly(t.deadline);
        if (t.phase == Phase.Joined) {
            settle(id, t.bet + t.bet + t.bet / 2);
        } else {
            finish(id);
        }
    }

    function cancel(uint256 id) external {
        Table storage t = tables[id];
        if (t.banker == address(0) || t.phase != Phase.Open) revert WrongPhase(id);
        if (msg.sender != t.banker) revert NotBanker(id);
        settle(id, 0);
    }

    function withdraw() external {
        uint256 amount = credits[msg.sender];
        if (amount == 0) revert NothingToWithdraw();
        credits[msg.sender] = 0;
        (bool ok, ) = msg.sender.call{value: amount}("");
        if (!ok) revert TransferFailed();
    }

    function escrow(uint256 id) external view returns (uint256) {
        return tables[id].bankroll + tables[id].bet;
    }

    function stake(uint256 id) external view returns (uint256) {
        return tables[id].bet;
    }

    function deckSeed(uint256 id) external view returns (bytes32) {
        return tables[id].seed;
    }

    function playerCards(uint256 id) external view returns (uint256) {
        return tables[id].playerCount;
    }

    /// Distribui as duas cartas de cada um; um natural encerra a mão.
    function deal(uint256 id, bytes32 seed) internal {
        Table storage t = tables[id];
        t.seed = seed;
        t.deadline = block.timestamp + TIMEOUT;
        t.phase = Phase.Dealt;
        drawPlayer(t);
        drawPlayer(t);
        drawDealer(t);
        drawDealer(t);
        bool playerNatural = handValue(t.playerTotal, t.playerAces) == 21;
        bool dealerNatural = handValue(t.dealerTotal, t.dealerAces) == 21;
        if (playerNatural && dealerNatural) {
            settle(id, t.bet);
        } else if (playerNatural) {
            settle(id, t.bet + t.bet + t.bet / 2);
        } else if (dealerNatural) {
            settle(id, 0);
        }
    }

    /// A banca compra até 17 e compara as mãos.
    function finish(uint256 id) internal {
        Table storage t = tables[id];
        while (handValue(t.dealerTotal, t.dealerAces) < 17) {
            drawDealer(t);
        }
        uint8 p = handValue(t.playerTotal, t.playerAces);
        uint8 d = handValue(t.dealerTotal, t.dealerAces);
        if (d > 21 || p > d) {
            settle(id, t.bet + t.bet);
        } else if (p == d) {
            settle(id, t.bet);
        } else {
            settle(id, 0);
        }
    }

    /// Paga o jogador e devolve o resto do pote à banca.
    function settle(uint256 id, uint256 playerPayout) internal {
        Table storage t = tables[id];
        uint256 bankerPayout = t.bankroll + t.bet - playerPayout;
        credits[t.player] += playerPayout;
        credits[t.banker] += bankerPayout;
        t.bankroll = 0;
        t.bet = 0;
        t.phase = Phase.Settled;
        emit Settled(id, playerPayout, bankerPayout);
    }

    function drawPlayer(Table storage t) internal {
        uint8 c = card(t.seed, t.next);
        t.next += 1;
        t.playerTotal += c;
        t.playerCount += 1;
        if (c == 1) {
            t.playerAces += 1;
        }
    }

    function drawDealer(Table storage t) internal {
        uint8 c = card(t.seed, t.next);
        t.next += 1;
        t.dealerTotal += c;
        if (c == 1) {
            t.dealerAces += 1;
        }
    }

    /// A carta i do baralho: 1 (ás) a 10, com as figuras valendo 10.
    function card(bytes32 seed, uint256 i) internal pure returns (uint8) {
        uint256 r = uint256(keccak256(abi.encode(seed, i))) % 13 + 1;
        return r > 10 ? 10 : uint8(r);
    }

    /// O valor da mão: um ás vale 11 se não estourar.
    function handValue(uint8 total, uint8 aces) internal pure returns (uint8) {
        if (aces > 0 && total <= 11) {
            return total + 10;
        }
        return total;
    }
}

/// Um jogador com código, que as sequências movem: entra nas mesas, pede cartas, para e saca.
/// Ele conta os próprios hits e anota o que um jogador calcularia com o bloco ao apostar; com
/// cashOut(true), é malicioso e saca de novo ao receber o saque.
contract Gambler {
    IBlackJack public immutable game;
    bool internal armed;
    mapping(uint256 => bool) public playing;
    mapping(uint256 => uint256) public hits;
    mapping(uint256 => bytes32) public predicted;
    /// O crédito que a mesa mostrava quando pagou pela última vez.
    uint256 internal creditWhenPaid;

    constructor(IBlackJack g) {
        game = g;
    }

    receive() external payable {
        if (msg.sender == address(game)) {
            creditWhenPaid = game.credits(address(this));
        }
        if (armed) {
            armed = false;
            try game.withdraw() {} catch {}
        }
    }

    function join(uint256 id, bytes32 seed) external payable {
        predicted[id] = keccak256(abi.encode(block.timestamp, block.prevrandao, address(this), id));
        game.join{value: msg.value}(id, seed);
        playing[id] = true;
    }

    function hit(uint256 id) external {
        game.hit(id);
        hits[id] += 1;
    }

    function stand(uint256 id) external {
        game.stand(id);
    }

    /// Saca o crédito; se reenter, tenta sacar de novo quando recebe. A mesa zera o crédito antes
    /// de pagar (checks-effects-interactions, visto por quem recebe) e paga uma vez só: o saldo
    /// dela cai exatamente o que o crédito valia.
    function cashOut(bool reenter) external {
        uint256 owed = game.credits(address(this));
        uint256 held = address(game).balance;
        armed = reenter;
        game.withdraw();
        armed = false;
        assert(creditWhenPaid == 0);
        assert(address(game).balance + owed == held);
    }
}

/// Contrato de teste: é a banca (guarda a semente e revela) e observa o jogador; os atores e o
/// atacante gerado também chamam a mesa diretamente. As invariantes valem para qualquer
/// implementação de IBlackJack.
contract BlackJackTest {
    address constant A1 = address(uint160(0x10000));
    address constant A2 = address(uint160(0x20000));
    address constant A3 = address(uint160(0x30000));

    IBlackJack public immutable game;
    Gambler public immutable gambler;

    uint256 internal banked;
    mapping(uint256 => bytes32) internal houseSeeds;

    constructor(IBlackJack g, Gambler p) {
        game = g;
        gambler = p;
    }

    receive() external payable {}

    /// Abre uma mesa como banca, com o valor recebido como bankroll.
    function bank(bytes32 secret) external payable {
        uint256 id = game.open{value: msg.value}(keccak256(abi.encode(secret)));
        houseSeeds[id] = secret;
        banked = id;
    }

    /// Revela a semente da última mesa aberta.
    function reveal() external {
        game.reveal(banked, houseSeeds[banked]);
    }

    /// Uma rodada de uma vez: abre uma mesa, o jogador entra com pct% do valor recebido (de 1% a
    /// 99%) e, se showSeed, a banca revela; senão, ela se recusa e o jogador espera o TIMEOUT.
    function round(bytes32 secret, bytes32 seed, uint8 pct, bool showSeed) external payable {
        uint256 b = msg.value * (1 + pct % 99) / 100;
        require(b > 0 && b < msg.value, "value");
        uint256 id = game.open{value: msg.value - b}(keccak256(abi.encode(secret)));
        houseSeeds[id] = secret;
        banked = id;
        gambler.join{value: b}(id, seed);
        if (showSeed) {
            try game.reveal(id, secret) {} catch {}
        }
    }

    function cashOut() external {
        game.withdraw();
    }

    /// A mesa guarda pelo menos o que deve: os créditos dos atores, da banca e do jogador e o
    /// pote das mesas em andamento.
    function invariant_solvent() public view returns (bool) {
        uint256 owed = game.credits(A1) + game.credits(A2) + game.credits(A3);
        owed += game.credits(address(this)) + game.credits(address(gambler));
        uint256 n = game.tableCount();
        uint256 i = 0;
        while (i < n) {
            owed += game.escrow(i);
            i += 1;
        }
        return address(game).balance >= owed;
    }

    /// A banca cobre o maior prêmio de cada mesa: o bankroll paga o natural (3:2) além de devolver
    /// a aposta. Confere a garantia de join antes de sair um natural.
    function invariant_covered() public view returns (bool) {
        uint256 n = game.tableCount();
        uint256 i = 0;
        while (i < n) {
            uint256 b = game.stake(i);
            if (game.escrow(i) - b < b + b / 2) {
                return false;
            }
            i += 1;
        }
        return true;
    }

    /// Só o jogador compra cartas para a própria mão: nas mesas do jogador, a mão tem as duas
    /// cartas iniciais e uma por hit que ele pediu.
    function invariant_onlyPlayerDraws() public view returns (bool) {
        uint256 n = game.tableCount();
        uint256 i = 0;
        while (i < n) {
            if (gambler.playing(i)) {
                uint256 c = game.playerCards(i);
                if (c != 0 && c != 2 + gambler.hits(i)) {
                    return false;
                }
            }
            i += 1;
        }
        return true;
    }

    /// Quem aposta não conhece o baralho: a semente não é a que o jogador calcula com o bloco.
    function invariant_unpredictableDeck() public view returns (bool) {
        uint256 n = game.tableCount();
        uint256 i = 0;
        while (i < n) {
            if (gambler.playing(i) && game.deckSeed(i) == gambler.predicted(i)) {
                return false;
            }
            i += 1;
        }
        return true;
    }
}
