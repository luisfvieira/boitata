// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Ether e payable (incremento 7 da F3b, ADR 0017): construtor payable, uma imutável
/// address payable, funções payable (uma delas com modificador), uma função interna que lê
/// msg.value, uma função que não é payable, address(this).balance e saldos de outras contas.
/// Os resultados esperados estão em hs/solpbt-core/test e, confirmados no EVM, em
/// tests/semantica/test/ExamplesF3b.t.sol.
contract Crowdfund {
    uint256 public constant MIN = 10;

    address payable public immutable beneficiary;
    uint256 public immutable goal;
    uint256 public immutable deadline;
    uint256 public seed;
    uint256 public raised;
    mapping(address => uint256) public contributions;

    error Closed(uint256 time, uint256 deadline);
    error TooSmall(uint256 amount, uint256 minimum);

    event Contributed(address indexed who, uint256 amount, uint256 total);

    modifier open() {
        if (block.timestamp >= deadline) revert Closed(block.timestamp, deadline);
        _;
    }

    constructor(address payable beneficiary_, uint256 goal_, uint256 duration) payable {
        beneficiary = beneficiary_;
        goal = goal_;
        deadline = block.timestamp + duration;
        seed = msg.value;
    }

    function contribute() external payable open returns (uint256) {
        if (msg.value < MIN) revert TooSmall(msg.value, MIN);
        credit(msg.sender);
        return raised;
    }

    function contributeFor(address who) external payable open {
        if (msg.value < MIN) revert TooSmall(msg.value, MIN);
        credit(who);
    }

    /// Lê o msg.value do quadro da função externa que a chamou.
    function credit(address who) internal {
        contributions[who] += msg.value;
        raised += msg.value;
        emit Contributed(who, msg.value, raised);
    }

    function reached() public view returns (bool) {
        return raised >= goal;
    }

    function held() external view returns (uint256) {
        return address(this).balance;
    }

    function balanceOf(address a) external view returns (uint256) {
        return a.balance;
    }

    function isBeneficiary(address a) external view returns (bool) {
        return a == beneficiary;
    }

    function payee() external view returns (address payable) {
        return payable(msg.sender);
    }

    function status() external view returns (uint256) {
        if (reached()) return 2;
        return block.timestamp < deadline ? 1 : 0;
    }
}

/// Contrato de teste (F11b): `boitata test examples/Crowdfund.sol` confere os invariantes depois
/// de cada passo.
contract CrowdfundTest {
    address constant A1 = address(uint160(0x10000));
    address constant A2 = address(uint160(0x20000));
    address constant A3 = address(uint160(0x30000));

    Crowdfund public immutable crowdfund;

    constructor(Crowdfund c) {
        crowdfund = c;
    }

    /// O contrato guarda exatamente o valor do construtor e as contribuições.
    function invariant_balanceMatches() public view returns (bool) {
        return crowdfund.held() == crowdfund.seed() + crowdfund.raised();
    }

    /// As contribuições dos atores cabem no total arrecadado.
    function invariant_contributionsWithinRaised() public view returns (bool) {
        uint256 sum = crowdfund.contributions(A1) + crowdfund.contributions(A2) + crowdfund.contributions(A3);
        return sum <= crowdfund.raised();
    }
}
