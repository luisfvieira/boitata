// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Estudo de caso: um cofre ERC-4626 (EIP-4626) sobre um token de teste. O cofre recebe ativos
/// (deposit, mint), emite cotas, que são um ERC-20, e devolve os ativos (withdraw, redeem). A
/// versão correta segue o OpenZeppelin, com uma cota e um ativo virtuais na conversão e o
/// arredondamento a favor do cofre; as variantes têm, cada uma, um defeito conhecido. O contrato
/// de teste VaultTest recebe o cofre pelo construtor (interface IERC4626), e a CLI roda uma
/// campanha para cada implementação:
///
///   boitata test case-studies/ERC4626.sol
///
/// Fora do padrão, por falta de recursos no MiniSol ou por serem irrelevantes aqui: name, symbol
/// e decimals; maxDeposit, maxMint, maxWithdraw e maxRedeem. A conversão usa x * y / d com
/// aritmética conferida, não o mulDiv de 512 bits do OpenZeppelin (que pede assembly): o token
/// de teste limita o total emitido a 2^120, o que mantém os produtos abaixo de 2^256.

/// O token dos ativos: um ERC-20 de teste com emissão livre (faucet) até um teto.
contract Asset {
    uint256 public constant CAP = 2 ** 120;

    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    error CapExceeded(uint256 supply, uint256 value);

    function mint(address to, uint256 value) external {
        if (value > CAP - totalSupply) revert CapExceeded(totalSupply, value);
        totalSupply += value;
        balanceOf[to] += value;
        emit Transfer(address(0), to, value);
    }

    function transfer(address to, uint256 value) external returns (bool) {
        balanceOf[msg.sender] -= value;
        balanceOf[to] += value;
        emit Transfer(msg.sender, to, value);
        return true;
    }

    function approve(address spender, uint256 value) external returns (bool) {
        allowance[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
        return true;
    }

    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        allowance[from][msg.sender] -= value;
        balanceOf[from] -= value;
        balanceOf[to] += value;
        emit Transfer(from, to, value);
        return true;
    }
}

interface IERC4626 {
    function asset() external view returns (address);
    function totalAssets() external view returns (uint256);
    function convertToShares(uint256 assets) external view returns (uint256);
    function convertToAssets(uint256 shares) external view returns (uint256);
    function previewDeposit(uint256 assets) external view returns (uint256);
    function previewMint(uint256 shares) external view returns (uint256);
    function previewWithdraw(uint256 assets) external view returns (uint256);
    function previewRedeem(uint256 shares) external view returns (uint256);
    function deposit(uint256 assets, address receiver) external returns (uint256);
    function mint(uint256 shares, address receiver) external returns (uint256);
    function withdraw(uint256 assets, address receiver, address owner) external returns (uint256);
    function redeem(uint256 shares, address receiver, address owner) external returns (uint256);
    function totalSupply() external view returns (uint256);
    function balanceOf(address account) external view returns (uint256);
    function allowance(address owner, address spender) external view returns (uint256);
    function approve(address spender, uint256 shares) external returns (bool);
    function transfer(address to, uint256 shares) external returns (bool);
    function transferFrom(address from, address to, uint256 shares) external returns (bool);
}

/// Versão correta.
contract Vault {
    Asset private immutable token;

    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);
    event Deposit(address indexed sender, address indexed owner, uint256 assets, uint256 shares);
    event Withdraw(
        address indexed sender, address indexed receiver, address indexed owner, uint256 assets, uint256 shares
    );

    error InsufficientAllowance(address owner, address spender, uint256 allowance, uint256 needed);
    error TransferFailed();

    constructor(Asset a) {
        token = a;
    }

    function asset() external view returns (address) {
        return address(token);
    }

    function totalAssets() public view returns (uint256) {
        return token.balanceOf(address(this));
    }

    function convertToShares(uint256 assets) external view returns (uint256) {
        return toShares(assets, false);
    }

    function convertToAssets(uint256 shares) external view returns (uint256) {
        return toAssets(shares, false);
    }

    function previewDeposit(uint256 assets) public view returns (uint256) {
        return toShares(assets, false);
    }

    function previewMint(uint256 shares) public view returns (uint256) {
        return toAssets(shares, true);
    }

    function previewWithdraw(uint256 assets) public view returns (uint256) {
        return toShares(assets, true);
    }

    function previewRedeem(uint256 shares) public view returns (uint256) {
        return toAssets(shares, false);
    }

    function deposit(uint256 assets, address receiver) external returns (uint256 shares) {
        shares = previewDeposit(assets);
        pull(assets);
        mintShares(receiver, shares);
        emit Deposit(msg.sender, receiver, assets, shares);
    }

    function mint(uint256 shares, address receiver) external returns (uint256 assets) {
        assets = previewMint(shares);
        pull(assets);
        mintShares(receiver, shares);
        emit Deposit(msg.sender, receiver, assets, shares);
    }

    function withdraw(uint256 assets, address receiver, address owner) external returns (uint256 shares) {
        shares = previewWithdraw(assets);
        spendAllowance(owner, shares);
        burnShares(owner, shares);
        push(receiver, assets);
        emit Withdraw(msg.sender, receiver, owner, assets, shares);
    }

    function redeem(uint256 shares, address receiver, address owner) external returns (uint256 assets) {
        assets = previewRedeem(shares);
        spendAllowance(owner, shares);
        burnShares(owner, shares);
        push(receiver, assets);
        emit Withdraw(msg.sender, receiver, owner, assets, shares);
    }

    function approve(address spender, uint256 shares) external returns (bool) {
        allowance[msg.sender][spender] = shares;
        emit Approval(msg.sender, spender, shares);
        return true;
    }

    function transfer(address to, uint256 shares) external returns (bool) {
        balanceOf[msg.sender] -= shares;
        balanceOf[to] += shares;
        emit Transfer(msg.sender, to, shares);
        return true;
    }

    function transferFrom(address from, address to, uint256 shares) external returns (bool) {
        spendAllowance(from, shares);
        balanceOf[from] -= shares;
        balanceOf[to] += shares;
        emit Transfer(from, to, shares);
        return true;
    }

    /// Ativos em cotas, com uma cota e um ativo virtuais: o primeiro depósito não fixa o preço.
    function toShares(uint256 assets, bool up) internal view returns (uint256) {
        return mulDiv(assets, totalSupply + 1, totalAssets() + 1, up);
    }

    /// Cotas em ativos, com a mesma cota e o mesmo ativo virtuais.
    function toAssets(uint256 shares, bool up) internal view returns (uint256) {
        return mulDiv(shares, totalAssets() + 1, totalSupply + 1, up);
    }

    function mulDiv(uint256 x, uint256 y, uint256 d, bool up) internal pure returns (uint256) {
        uint256 z = x * y;
        return z / d + (up && z % d != 0 ? 1 : 0);
    }

    function spendAllowance(address owner, uint256 shares) internal {
        if (msg.sender != owner) {
            uint256 allowed = allowance[owner][msg.sender];
            if (allowed < shares) revert InsufficientAllowance(owner, msg.sender, allowed, shares);
            allowance[owner][msg.sender] = allowed - shares;
        }
    }

    function mintShares(address receiver, uint256 shares) internal {
        totalSupply += shares;
        balanceOf[receiver] += shares;
        emit Transfer(address(0), receiver, shares);
    }

    function burnShares(address owner, uint256 shares) internal {
        balanceOf[owner] -= shares;
        totalSupply -= shares;
        emit Transfer(owner, address(0), shares);
    }

    function pull(uint256 assets) internal {
        bool ok = token.transferFrom(msg.sender, address(this), assets);
        if (!ok) revert TransferFailed();
    }

    function push(address receiver, uint256 assets) internal {
        bool ok = token.transfer(receiver, assets);
        if (!ok) revert TransferFailed();
    }
}

/// Variante com arredondamento a favor de quem saca: previewWithdraw arredonda as cotas para
/// baixo. Com o preço da cota acima de 1 (depois de uma doação ao cofre), um saque pequeno
/// queima zero cotas e leva os ativos dos outros.
contract VaultWithdrawRoundsDown {
    Asset private immutable token;

    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);
    event Deposit(address indexed sender, address indexed owner, uint256 assets, uint256 shares);
    event Withdraw(
        address indexed sender, address indexed receiver, address indexed owner, uint256 assets, uint256 shares
    );

    error InsufficientAllowance(address owner, address spender, uint256 allowance, uint256 needed);
    error TransferFailed();

    constructor(Asset a) {
        token = a;
    }

    function asset() external view returns (address) {
        return address(token);
    }

    function totalAssets() public view returns (uint256) {
        return token.balanceOf(address(this));
    }

    function convertToShares(uint256 assets) external view returns (uint256) {
        return toShares(assets, false);
    }

    function convertToAssets(uint256 shares) external view returns (uint256) {
        return toAssets(shares, false);
    }

    function previewDeposit(uint256 assets) public view returns (uint256) {
        return toShares(assets, false);
    }

    function previewMint(uint256 shares) public view returns (uint256) {
        return toAssets(shares, true);
    }

    function previewWithdraw(uint256 assets) public view returns (uint256) {
        // BUG: arredonda para baixo; o padrão manda arredondar a favor do cofre (para cima).
        return toShares(assets, false);
    }

    function previewRedeem(uint256 shares) public view returns (uint256) {
        return toAssets(shares, false);
    }

    function deposit(uint256 assets, address receiver) external returns (uint256 shares) {
        shares = previewDeposit(assets);
        pull(assets);
        mintShares(receiver, shares);
        emit Deposit(msg.sender, receiver, assets, shares);
    }

    function mint(uint256 shares, address receiver) external returns (uint256 assets) {
        assets = previewMint(shares);
        pull(assets);
        mintShares(receiver, shares);
        emit Deposit(msg.sender, receiver, assets, shares);
    }

    function withdraw(uint256 assets, address receiver, address owner) external returns (uint256 shares) {
        shares = previewWithdraw(assets);
        spendAllowance(owner, shares);
        burnShares(owner, shares);
        push(receiver, assets);
        emit Withdraw(msg.sender, receiver, owner, assets, shares);
    }

    function redeem(uint256 shares, address receiver, address owner) external returns (uint256 assets) {
        assets = previewRedeem(shares);
        spendAllowance(owner, shares);
        burnShares(owner, shares);
        push(receiver, assets);
        emit Withdraw(msg.sender, receiver, owner, assets, shares);
    }

    function approve(address spender, uint256 shares) external returns (bool) {
        allowance[msg.sender][spender] = shares;
        emit Approval(msg.sender, spender, shares);
        return true;
    }

    function transfer(address to, uint256 shares) external returns (bool) {
        balanceOf[msg.sender] -= shares;
        balanceOf[to] += shares;
        emit Transfer(msg.sender, to, shares);
        return true;
    }

    function transferFrom(address from, address to, uint256 shares) external returns (bool) {
        spendAllowance(from, shares);
        balanceOf[from] -= shares;
        balanceOf[to] += shares;
        emit Transfer(from, to, shares);
        return true;
    }

    /// Ativos em cotas, com uma cota e um ativo virtuais: o primeiro depósito não fixa o preço.
    function toShares(uint256 assets, bool up) internal view returns (uint256) {
        return mulDiv(assets, totalSupply + 1, totalAssets() + 1, up);
    }

    /// Cotas em ativos, com a mesma cota e o mesmo ativo virtuais.
    function toAssets(uint256 shares, bool up) internal view returns (uint256) {
        return mulDiv(shares, totalAssets() + 1, totalSupply + 1, up);
    }

    function mulDiv(uint256 x, uint256 y, uint256 d, bool up) internal pure returns (uint256) {
        uint256 z = x * y;
        return z / d + (up && z % d != 0 ? 1 : 0);
    }

    function spendAllowance(address owner, uint256 shares) internal {
        if (msg.sender != owner) {
            uint256 allowed = allowance[owner][msg.sender];
            if (allowed < shares) revert InsufficientAllowance(owner, msg.sender, allowed, shares);
            allowance[owner][msg.sender] = allowed - shares;
        }
    }

    function mintShares(address receiver, uint256 shares) internal {
        totalSupply += shares;
        balanceOf[receiver] += shares;
        emit Transfer(address(0), receiver, shares);
    }

    function burnShares(address owner, uint256 shares) internal {
        balanceOf[owner] -= shares;
        totalSupply -= shares;
        emit Transfer(owner, address(0), shares);
    }

    function pull(uint256 assets) internal {
        bool ok = token.transferFrom(msg.sender, address(this), assets);
        if (!ok) revert TransferFailed();
    }

    function push(address receiver, uint256 assets) internal {
        bool ok = token.transfer(receiver, assets);
        if (!ok) revert TransferFailed();
    }
}

/// Variante sem a cota e o ativo virtuais: o cofre vazio converte 1:1 e, depois, pela razão
/// entre as cotas e os ativos. O primeiro depositante compra uma cota, doa ativos direto ao
/// cofre e infla o preço da cota: o depósito seguinte recebe zero cotas, e o atacante resgata
/// tudo (o ataque de inflação).
contract VaultNoOffset {
    Asset private immutable token;

    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);
    event Deposit(address indexed sender, address indexed owner, uint256 assets, uint256 shares);
    event Withdraw(
        address indexed sender, address indexed receiver, address indexed owner, uint256 assets, uint256 shares
    );

    error InsufficientAllowance(address owner, address spender, uint256 allowance, uint256 needed);
    error TransferFailed();

    constructor(Asset a) {
        token = a;
    }

    function asset() external view returns (address) {
        return address(token);
    }

    function totalAssets() public view returns (uint256) {
        return token.balanceOf(address(this));
    }

    function convertToShares(uint256 assets) external view returns (uint256) {
        return toShares(assets, false);
    }

    function convertToAssets(uint256 shares) external view returns (uint256) {
        return toAssets(shares, false);
    }

    function previewDeposit(uint256 assets) public view returns (uint256) {
        return toShares(assets, false);
    }

    function previewMint(uint256 shares) public view returns (uint256) {
        return toAssets(shares, true);
    }

    function previewWithdraw(uint256 assets) public view returns (uint256) {
        return toShares(assets, true);
    }

    function previewRedeem(uint256 shares) public view returns (uint256) {
        return toAssets(shares, false);
    }

    function deposit(uint256 assets, address receiver) external returns (uint256 shares) {
        shares = previewDeposit(assets);
        pull(assets);
        mintShares(receiver, shares);
        emit Deposit(msg.sender, receiver, assets, shares);
    }

    function mint(uint256 shares, address receiver) external returns (uint256 assets) {
        assets = previewMint(shares);
        pull(assets);
        mintShares(receiver, shares);
        emit Deposit(msg.sender, receiver, assets, shares);
    }

    function withdraw(uint256 assets, address receiver, address owner) external returns (uint256 shares) {
        shares = previewWithdraw(assets);
        spendAllowance(owner, shares);
        burnShares(owner, shares);
        push(receiver, assets);
        emit Withdraw(msg.sender, receiver, owner, assets, shares);
    }

    function redeem(uint256 shares, address receiver, address owner) external returns (uint256 assets) {
        assets = previewRedeem(shares);
        spendAllowance(owner, shares);
        burnShares(owner, shares);
        push(receiver, assets);
        emit Withdraw(msg.sender, receiver, owner, assets, shares);
    }

    function approve(address spender, uint256 shares) external returns (bool) {
        allowance[msg.sender][spender] = shares;
        emit Approval(msg.sender, spender, shares);
        return true;
    }

    function transfer(address to, uint256 shares) external returns (bool) {
        balanceOf[msg.sender] -= shares;
        balanceOf[to] += shares;
        emit Transfer(msg.sender, to, shares);
        return true;
    }

    function transferFrom(address from, address to, uint256 shares) external returns (bool) {
        spendAllowance(from, shares);
        balanceOf[from] -= shares;
        balanceOf[to] += shares;
        emit Transfer(from, to, shares);
        return true;
    }

    // BUG: sem a cota e o ativo virtuais, o primeiro depósito fixa o preço, e uma doação o infla.
    function toShares(uint256 assets, bool up) internal view returns (uint256) {
        if (totalSupply == 0) {
            return assets;
        }
        return mulDiv(assets, totalSupply, totalAssets(), up);
    }

    function toAssets(uint256 shares, bool up) internal view returns (uint256) {
        if (totalSupply == 0) {
            return shares;
        }
        return mulDiv(shares, totalAssets(), totalSupply, up);
    }

    function mulDiv(uint256 x, uint256 y, uint256 d, bool up) internal pure returns (uint256) {
        uint256 z = x * y;
        return z / d + (up && z % d != 0 ? 1 : 0);
    }

    function spendAllowance(address owner, uint256 shares) internal {
        if (msg.sender != owner) {
            uint256 allowed = allowance[owner][msg.sender];
            if (allowed < shares) revert InsufficientAllowance(owner, msg.sender, allowed, shares);
            allowance[owner][msg.sender] = allowed - shares;
        }
    }

    function mintShares(address receiver, uint256 shares) internal {
        totalSupply += shares;
        balanceOf[receiver] += shares;
        emit Transfer(address(0), receiver, shares);
    }

    function burnShares(address owner, uint256 shares) internal {
        balanceOf[owner] -= shares;
        totalSupply -= shares;
        emit Transfer(owner, address(0), shares);
    }

    function pull(uint256 assets) internal {
        bool ok = token.transferFrom(msg.sender, address(this), assets);
        if (!ok) revert TransferFailed();
    }

    function push(address receiver, uint256 assets) internal {
        bool ok = token.transfer(receiver, assets);
        if (!ok) revert TransferFailed();
    }
}

/// Variante sem controle de acesso no resgate: redeem não gasta a allowance de cotas quando
/// quem chama não é o dono, e qualquer um resgata as cotas dos outros para si.
contract VaultOpenRedeem {
    Asset private immutable token;

    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);
    event Deposit(address indexed sender, address indexed owner, uint256 assets, uint256 shares);
    event Withdraw(
        address indexed sender, address indexed receiver, address indexed owner, uint256 assets, uint256 shares
    );

    error InsufficientAllowance(address owner, address spender, uint256 allowance, uint256 needed);
    error TransferFailed();

    constructor(Asset a) {
        token = a;
    }

    function asset() external view returns (address) {
        return address(token);
    }

    function totalAssets() public view returns (uint256) {
        return token.balanceOf(address(this));
    }

    function convertToShares(uint256 assets) external view returns (uint256) {
        return toShares(assets, false);
    }

    function convertToAssets(uint256 shares) external view returns (uint256) {
        return toAssets(shares, false);
    }

    function previewDeposit(uint256 assets) public view returns (uint256) {
        return toShares(assets, false);
    }

    function previewMint(uint256 shares) public view returns (uint256) {
        return toAssets(shares, true);
    }

    function previewWithdraw(uint256 assets) public view returns (uint256) {
        return toShares(assets, true);
    }

    function previewRedeem(uint256 shares) public view returns (uint256) {
        return toAssets(shares, false);
    }

    function deposit(uint256 assets, address receiver) external returns (uint256 shares) {
        shares = previewDeposit(assets);
        pull(assets);
        mintShares(receiver, shares);
        emit Deposit(msg.sender, receiver, assets, shares);
    }

    function mint(uint256 shares, address receiver) external returns (uint256 assets) {
        assets = previewMint(shares);
        pull(assets);
        mintShares(receiver, shares);
        emit Deposit(msg.sender, receiver, assets, shares);
    }

    function withdraw(uint256 assets, address receiver, address owner) external returns (uint256 shares) {
        shares = previewWithdraw(assets);
        spendAllowance(owner, shares);
        burnShares(owner, shares);
        push(receiver, assets);
        emit Withdraw(msg.sender, receiver, owner, assets, shares);
    }

    function redeem(uint256 shares, address receiver, address owner) external returns (uint256 assets) {
        assets = previewRedeem(shares);
        // BUG: falta gastar (e conferir) a allowance de quem chama.
        burnShares(owner, shares);
        push(receiver, assets);
        emit Withdraw(msg.sender, receiver, owner, assets, shares);
    }

    function approve(address spender, uint256 shares) external returns (bool) {
        allowance[msg.sender][spender] = shares;
        emit Approval(msg.sender, spender, shares);
        return true;
    }

    function transfer(address to, uint256 shares) external returns (bool) {
        balanceOf[msg.sender] -= shares;
        balanceOf[to] += shares;
        emit Transfer(msg.sender, to, shares);
        return true;
    }

    function transferFrom(address from, address to, uint256 shares) external returns (bool) {
        spendAllowance(from, shares);
        balanceOf[from] -= shares;
        balanceOf[to] += shares;
        emit Transfer(from, to, shares);
        return true;
    }

    /// Ativos em cotas, com uma cota e um ativo virtuais: o primeiro depósito não fixa o preço.
    function toShares(uint256 assets, bool up) internal view returns (uint256) {
        return mulDiv(assets, totalSupply + 1, totalAssets() + 1, up);
    }

    /// Cotas em ativos, com a mesma cota e o mesmo ativo virtuais.
    function toAssets(uint256 shares, bool up) internal view returns (uint256) {
        return mulDiv(shares, totalAssets() + 1, totalSupply + 1, up);
    }

    function mulDiv(uint256 x, uint256 y, uint256 d, bool up) internal pure returns (uint256) {
        uint256 z = x * y;
        return z / d + (up && z % d != 0 ? 1 : 0);
    }

    function spendAllowance(address owner, uint256 shares) internal {
        if (msg.sender != owner) {
            uint256 allowed = allowance[owner][msg.sender];
            if (allowed < shares) revert InsufficientAllowance(owner, msg.sender, allowed, shares);
            allowance[owner][msg.sender] = allowed - shares;
        }
    }

    function mintShares(address receiver, uint256 shares) internal {
        totalSupply += shares;
        balanceOf[receiver] += shares;
        emit Transfer(address(0), receiver, shares);
    }

    function burnShares(address owner, uint256 shares) internal {
        balanceOf[owner] -= shares;
        totalSupply -= shares;
        emit Transfer(owner, address(0), shares);
    }

    function pull(uint256 assets) internal {
        bool ok = token.transferFrom(msg.sender, address(this), assets);
        if (!ok) revert TransferFailed();
    }

    function push(address receiver, uint256 assets) internal {
        bool ok = token.transfer(receiver, assets);
        if (!ok) revert TransferFailed();
    }
}

/// Uma vítima com código, que as sequências também movem: deposita ativos novos do faucet.
contract Depositor {
    IERC4626 public immutable vault;
    Asset public immutable asset;

    constructor(IERC4626 v, Asset a) {
        vault = v;
        asset = a;
    }

    function deposit(uint256 assets) external returns (uint256 shares) {
        asset.mint(address(this), assets);
        bool ok = asset.approve(address(vault), assets);
        require(ok, "approve");
        shares = vault.deposit(assets, address(this));
    }
}

/// Contrato de teste: as verificações valem para qualquer implementação de IERC4626. Ele
/// deposita e saca com ativos do faucet; os atores, o Depositor e o atacante gerado também
/// chamam o cofre e o token diretamente (uma transferência do token ao cofre é uma doação).
contract VaultTest {
    IERC4626 public immutable vault;
    Asset public immutable asset;
    Depositor public immutable depositor;

    constructor(IERC4626 v, Asset a, Depositor d) {
        vault = v;
        asset = a;
        depositor = d;
    }

    /// As cotas valem no máximo o que o cofre guarda.
    function invariant_backed() public view returns (bool) {
        return vault.convertToAssets(vault.totalSupply()) <= vault.totalAssets();
    }

    /// Deposita ativos novos do faucet em nome do teste.
    function deposit(uint256 assets) external {
        asset.mint(address(this), assets);
        bool ok = asset.approve(address(vault), assets);
        require(ok, "approve");
        vault.deposit(assets, address(this));
    }

    /// Um saque de ativos queima cotas: o arredondamento favorece o cofre.
    function withdrawBurns(uint256 assets) external {
        if (assets == 0) {
            return;
        }
        uint256 before = vault.balanceOf(address(this));
        vault.withdraw(assets, address(this), address(this));
        assert(vault.balanceOf(address(this)) < before);
    }

    /// Resgatar as cotas de outro sem allowance suficiente reverte.
    function redeemWithoutAllowance(address owner, uint256 shares) external {
        if (owner == address(this) || shares == 0 || vault.allowance(owner, address(this)) >= shares) {
            return;
        }
        try vault.redeem(shares, address(this), owner) {
            assert(false);
        } catch {}
    }

    /// Ataque de inflação a partir do cofre vazio: o teste deposita seed, doa donation ao cofre,
    /// o Depositor deposita victim, e o teste resgata as suas cotas. O ataque não dá lucro: o
    /// teste recebe no máximo o que pôs. Num cofre com cotas ou ativos, quem deposita perde para
    /// os outros cotistas até o valor de uma cota no arredondamento, e o teste pode ganhar essa
    /// sobra sem ataque nenhum; por isso o ataque só começa do cofre vazio.
    function inflation(uint256 seed, uint256 donation, uint256 victim) external {
        if (vault.totalSupply() != 0 || vault.totalAssets() != 0) {
            return;
        }
        asset.mint(address(this), seed + donation);
        bool ok = asset.approve(address(vault), seed);
        require(ok, "approve");
        vault.deposit(seed, address(this));
        ok = asset.transfer(address(vault), donation);
        require(ok, "donate");
        depositor.deposit(victim);
        uint256 out = vault.redeem(vault.balanceOf(address(this)), address(this), address(this));
        assert(out <= seed + donation);
    }
}
