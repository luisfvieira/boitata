// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// keccak256 (F11a, ADR 0026): cara ou coroa entre dois jogadores com commit-reveal. Cada um
/// publica o hash do seu segredo com um sal e o próprio endereço, depois revela o segredo; o
/// vencedor sai do hash dos dois segredos. Usa abi.encode com um literal numa constante,
/// abi.encodePacked de bytes32, uint256 e address, e abi.encode de leituras de storage.
/// Os resultados esperados estão em hs/solpbt-core/test e, confirmados no EVM, em
/// tests/semantica/test/ExamplesF11.t.sol.
contract CoinFlip {
    bytes32 public constant DOMAIN = keccak256(abi.encode(1));

    address public immutable alice;
    address public immutable bob;
    mapping(address => bytes32) public commitments;
    mapping(address => uint256) public secrets;
    mapping(address => bool) public revealed;

    error NotPlayer(address who);
    error BadReveal(address who);
    error Pending();

    event Committed(address indexed who, bytes32 commitment);
    event Revealed(address indexed who, uint256 secret);

    modifier onlyPlayer() {
        if (msg.sender != alice && msg.sender != bob) revert NotPlayer(msg.sender);
        _;
    }

    constructor(address a, address b) {
        alice = a;
        bob = b;
    }

    function commitmentOf(uint256 secret, bytes32 salt, address who) public pure returns (bytes32) {
        return keccak256(abi.encodePacked(DOMAIN, secret, salt, who));
    }

    function commit(bytes32 c) external onlyPlayer {
        require(commitments[msg.sender] == bytes32(0), "already committed");
        commitments[msg.sender] = c;
        emit Committed(msg.sender, c);
    }

    function reveal(uint256 secret, bytes32 salt) external onlyPlayer {
        if (commitmentOf(secret, salt, msg.sender) != commitments[msg.sender]) revert BadReveal(msg.sender);
        require(!revealed[msg.sender], "already revealed");
        secrets[msg.sender] = secret;
        revealed[msg.sender] = true;
        emit Revealed(msg.sender, secret);
    }

    function winner() external view returns (address) {
        if (!revealed[alice] || !revealed[bob]) revert Pending();
        uint256 bit = uint256(keccak256(abi.encode(secrets[alice], secrets[bob]))) % 2;
        return bit == 0 ? alice : bob;
    }
}

/// Contrato de teste (F11b): `boitata test examples/CoinFlip.sol` confere o invariante depois de
/// cada passo.
contract CoinFlipTest {
    CoinFlip public immutable game;

    constructor(CoinFlip g) {
        game = g;
    }

    /// Quem revelou tinha publicado o hash: nenhum hash do commit é zero.
    function invariant_revealedWasCommitted() public view returns (bool) {
        address a = game.alice();
        address b = game.bob();
        return (!game.revealed(a) || game.commitments(a) != bytes32(0))
            && (!game.revealed(b) || game.commitments(b) != bytes32(0));
    }
}
