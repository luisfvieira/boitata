# Parte 1 — Propriedades em Solidity

Nesta parte, você escreve propriedades em Solidity para um contrato e as testa com a linha de
comando `boitata`. Não é preciso saber Haskell. O exemplo é um cofre de poupança com depósitos
travados por um prazo e uma taxa no saque. Há a versão correta e duas variantes com defeito:
uma reentrância e um overflow em `unchecked`. Os arquivos estão em
[`solidity/`](solidity/): o contrato e o teste em [`Savings.sol`](solidity/Savings.sol), a
configuração em [`boitata.toml`](solidity/boitata.toml) e a saída esperada em
[`expected.txt`](solidity/expected.txt).

## 1. Preparação

O `boitata` é compilado a partir do código-fonte. A toolchain é descrita no
[README](../../README.pt-BR.md#toolchain), e o interpretador vem do Rocq, que precisa ser extraído
antes da compilação Haskell:

```sh
scripts/setup-toolchain.sh          # GHC, cabal, Rocq e Foundry no $HOME (uma vez)
eval $(opam env --switch=solpbt)
make -C coq                         # provas e extração do interpretador
cabal build boitata
alias boitata="$(cabal list-bin boitata)"
```

O `boitata` executa os contratos no interpretador do MiniSol, o subconjunto de Solidity 0.8.x com
semântica formal ([especificação](../semantica/minisol.tex)). O MiniSol cobre o dia a dia de
um contrato: tipos valor, `mapping`, arrays, structs, enums, modificadores, eventos, erros
customizados, ether, chamadas externas, `try`/`catch` e `keccak256`. Ficam de fora herança,
`import`, bibliotecas, `assembly`, `new` e `delegatecall`. Um recurso fora do subconjunto dá um
erro que cita a restrição. Por isso, o contrato e o teste ficam num só arquivo.

## 2. O contrato

O cofre guarda o saldo de cada conta e o instante em que ele destrava. O saque paga o saldo
menos uma taxa em pontos-base. A interface é o que o teste enxerga:

```solidity
interface ISavings {
    function deposit() external payable;
    function withdraw() external;
    function balances(address account) external view returns (uint256);
    function fee(uint256 amount) external view returns (uint256);
}
```

A versão correta zera o saldo antes de enviar o ether
([checks-effects-interactions](https://docs.soliditylang.org/en/latest/security-considerations.html#use-the-checks-effects-interactions-pattern)):

```solidity
/// Versão correta.
contract Savings {
    uint256 public immutable lockTime;
    uint256 public immutable feeBps;
    mapping(address => uint256) public balances;
    mapping(address => uint256) public unlockAt;

    error Locked(uint256 unlockAt);
    error NothingToWithdraw();
    error TransferFailed();

    /// @custom:boitata-args 1 days, 50
    constructor(uint256 lock, uint256 bps) {
        require(bps <= 10000, "taxa acima de 100%");
        lockTime = lock;
        feeBps = bps;
    }

    function deposit() external payable {
        balances[msg.sender] += msg.value;
        unlockAt[msg.sender] = block.timestamp + lockTime;
    }

    function fee(uint256 amount) public view returns (uint256) {
        return amount * feeBps / 10000;
    }

    function withdraw() external {
        uint256 amount = balances[msg.sender];
        if (amount == 0) revert NothingToWithdraw();
        if (block.timestamp < unlockAt[msg.sender]) revert Locked(unlockAt[msg.sender]);
        balances[msg.sender] = 0;
        (bool ok, ) = msg.sender.call{value: amount - fee(amount)}("");
        if (!ok) revert TransferFailed();
    }
}
```

A primeira variante zera o saldo depois de pagar. Quem recebe o ether pode chamar `withdraw` de
novo antes disso e sacar o mesmo saldo duas vezes:

```solidity
/// BUG: zera o saldo depois de pagar; quem recebe pode reentrar em withdraw.
contract SavingsReentrant {
    // ...
        (bool ok, ) = msg.sender.call{value: amount - fee(amount)}("");
        if (!ok) revert TransferFailed();
        balances[msg.sender] = 0;
    }
}
```

A segunda calcula a taxa em `unchecked`. Com um valor grande, a multiplicação dá a volta, e a
taxa sai menor do que deveria:

```solidity
/// BUG: calcula a taxa em unchecked; com um valor grande, a multiplicação dá a volta.
contract SavingsUncheckedFee {
    // ...
    function fee(uint256 amount) public view returns (uint256) {
        unchecked {
            return amount * feeBps / 10000;
        }
    }
```

## 3. O contrato de teste

Um contrato com funções `invariant_*` ou `property_*` é um contrato de teste. Cada um é a raiz
de uma campanha: o `boitata` o implanta junto com o que o construtor dele pede, gera sequências
de transações contra os contratos implantados e confere as propriedades.

```solidity
contract SavingsTest {
    address constant A1 = address(uint160(0x10000));
    address constant A2 = address(uint160(0x20000));
    address constant A3 = address(uint160(0x30000));

    ISavings public immutable savings;

    constructor(ISavings s) {
        savings = s;
    }

    /// O cofre guarda pelo menos o que deve aos atores.
    function invariant_solvent() public view returns (bool) {
        uint256 owed = savings.balances(A1) + savings.balances(A2) + savings.balances(A3);
        return address(savings).balance >= owed;
    }

    /// A taxa nunca passa do valor sacado (sem retorno: quebra revertendo).
    function invariant_feeBounded() public view {
        require(savings.fee(1 ether) <= 1 ether);
    }

    /// Sacar mais nunca custa uma taxa menor.
    function property_feeMonotonic(uint256 a, uint256 b) public view returns (bool) {
        require(a <= b);
        return savings.fee(a) <= savings.fee(b);
    }
}
```

**Como os contratos são implantados.** O MiniSol não cria contratos a partir de contratos, então
o teste recebe pelo construtor o que observa. Um parâmetro de tipo contrato recebe uma
instância desse contrato. Um parâmetro de tipo interface recebe um contrato do arquivo que tem
todas as funções dela. Aqui, `ISavings` tem três implementações, e o `boitata` roda uma campanha
para cada uma: `SavingsTest[ISavings=Savings]`, `SavingsTest[ISavings=SavingsReentrant]` e
`SavingsTest[ISavings=SavingsUncheckedFee]`. Assim, o mesmo teste serve para a versão correta e
para as variantes, sem configuração.

**Atores.** As transações saem de três contas, `0x10000`, `0x20000` e `0x30000`, que começam
com 100 ether cada. O primeiro ator implanta tudo. As constantes `A1`, `A2` e `A3` são esses
endereços, e o teste os usa para somar o que o cofre deve.

**Invariantes.** Uma função `invariant_*` é `view` ou `pure` e não tem parâmetros. Ela é chamada
depois de cada passo, com o primeiro ator como remetente.
- Se devolve `bool`, ela quebra quando devolve `false` ou reverte, como `invariant_solvent`.
- Se não devolve nada, ela só quebra revertendo, como as do Foundry. É o caso de
  `invariant_feeBounded`.

**Propriedades com argumentos.** Uma função `property_*` é `view` ou `pure` e devolve `bool`. Ela
é chamada como um passo da sequência, com argumentos gerados, e falha quando devolve `false`. Um
revert descarta o caso, então `require` expressa uma pré-condição: em `property_feeMonotonic`,
o `require(a <= b)` descarta os pares fora de ordem. A exceção é um `Panic` com um dos códigos
de `fail-on-panic`, que é sempre uma falha. O padrão é só `0x01`, o de `assert`.

**`assert` em qualquer lugar.** Um `assert` que falha em qualquer chamada, num contrato
qualquer, é uma falha, mesmo sem propriedades. Um arquivo sem contrato de teste também é
testado: as raízes passam a ser os contratos de que nenhum construtor depende, e só os `assert`
são conferidos.

**Os nomes valem.** As funções `invariant_*` e `property_*` não são chamadas como as demais.
Declaradas de outro jeito, com parâmetros num invariante, sem `view` ou com outro retorno, elas
tornam a campanha inválida, e o `boitata` diz por quê.

## 4. Argumentos do construtor

O construtor do cofre recebe o prazo e a taxa. A tag NatSpec `@custom:boitata-args` dá os valores,
na mesma ordem dos parâmetros:

```solidity
    /// @custom:boitata-args 1 days, 50
    constructor(uint256 lock, uint256 bps) {
```

Os valores aceitam unidades (`1 days`, `2 ether`, `5 gwei`), hexadecimal, `_` entre dígitos,
notação científica (`1e18`), `true`/`false`, `actor1`/`actor2`/`actor3`, o nome de um contrato
implantado (o endereço dele), `[...]` para arrays e `(...)` para structs. Um `_` no lugar de um
valor deixa a escolha para o `boitata`. Outras tags:
- `@custom:boitata-value <quantia>` no construtor envia ether na implantação, se ele for
  `payable`;
- `@custom:boitata-skip` no contrato o deixa de fora.

O solc só aceita tags próprias com o prefixo `custom:`. O `boitata` avisa de uma tag desconhecida
ou fora do lugar.

Sem a tag, um parâmetro que não é contrato nem interface recebe um valor gerado da semente. Os
inteiros gerados são pequenos e positivos, porque parâmetros de construtor costumam ser
configuração. Se a implantação reverte, o `boitata` gera de novo, até 20 vezes. Cada sequência da
campanha parte de uma implantação com valores próprios, então as propriedades precisam valer para
quaisquer argumentos que o construtor aceite. No relatório, os valores gerados aparecem marcados com
`*`, já reduzidos com o contraexemplo.

## 5. A configuração

O arquivo `boitata.toml` é procurado no diretório atual e nos de cima. O do exemplo diz quais
arquivos testar e aumenta o número de sequências:

```toml
files = ["Savings.sol"]

[test]
runs = 2000
```

Com o padrão de 500 sequências, a reentrância escapa em algumas sementes. Achá-la exige um
depósito do atacante, a espera de um dia e o saque, numa ordem certa. Com 2000 sequências, ela
foi achada nas 100 primeiras sementes.

Uma opção da linha de comando vence a do arquivo, que vence a tag NatSpec. As opções principais:

| `boitata.toml` (`[test]`) | Linha de comando | Padrão | O que faz |
|---|---|---|---|
| `runs` | `--runs N` | 500 | Sequências por campanha |
| `max-length` | `--max-length N` | 30 | Passos por sequência, no máximo |
| `seed` | `--seed N` | sorteada | Semente: o mesmo número reproduz a execução |
| `block-steps` | `--no-block-steps` | ligado | Passos que avançam o relógio (`warp`) e o bloco (`roll`) e trocam o `prevrandao` |
| `attacker` | `--no-attacker` | ligado | O contrato atacante gerado |
| `vary-args` | | ligado | Argumentos de construtor gerados novos a cada sequência; desligado, um sorteio por campanha |
| `fail-on-panic` | | `[1]` | Códigos de `Panic` que contam como falha, em qualquer chamada |
| `dictionary` | | `[]` | Inteiros extras para os geradores |
| `actors` | | os três | Endereços dos atores |
| `actor-balance` | | `"100 ether"` | Saldo inicial de cada ator |
| `shrink-budget` | | 20000 | Execuções permitidas na redução do contraexemplo |
| `candidates` | | 8 | Sequências que falham reduzidas antes de escolher a menor |

Na seção `[contract.<Nome>]` ficam os argumentos de um contrato (`args = "1 days, 50"`), o valor
enviado (`value`) e `skip`, com a sintaxe da NatSpec. Na seção `[export]` ficam `dir`, `strict`
e `source` (próxima seção). Inteiros grandes vão entre aspas, porque os inteiros do TOML têm 64
bits.

## 6. Rodando

No diretório do exemplo, `boitata check` lê o arquivo e lista as campanhas, com as implantações,
sem rodá-las. `boitata test` as roda:

```text
boitata 0.3.0.0 · seed 1 · 2000 sequences of up to 30 steps per campaign

Savings.sol
  OK      SavingsTest[ISavings=Savings]  (2000 sequences, 23378 steps, 31% unsuccessful)
  FAILED  SavingsTest[ISavings=SavingsReentrant]
          deployed: savingsReentrant = SavingsReentrant(lock = 86400, bps = 50)
          deployed: savingsTest = SavingsTest(s = savingsReentrant)
          invariant broken: SavingsTest.invariant_solvent()
          counterexample with 5 steps (seed 1, sequence 375 after 1230 steps, shrunk from 10 steps):
            1. actor1 → BoitataAttacker(boitataAttacker).arm_withdraw()  ⇒ ok
            2. actor1 → BoitataAttacker(boitataAttacker).call_deposit{value: 1}()  ⇒ ok
            3. actor1 → SavingsReentrant(savingsReentrant).deposit{value: 1}()  ⇒ ok
            4. warp +86400 s  ⇒ ok
            5. actor1 → BoitataAttacker(boitataAttacker).call_withdraw()  ⇒ ok
```

A saída é em inglês. `OK` é uma campanha que passou, e `FAILED`, uma em que uma propriedade falhou. A
versão correta passou. `unsuccessful` é a fração de passos que reverteram, como um saque antes do
prazo. Uma fração alta demais indica que as sequências quase não avançam o estado.

**O atacante gerado.** A reentrância foi achada por um contrato que o teste não declara. A partir
da interface dos contratos implantados, o `boitata` escreve o `BoitataAttacker`, um ator com
código:
- `call_f(...)` chama `f` no alvo, repassando o ether recebido;
- `arm_f(...)` guarda uma chamada a `f` para depois;
- o `receive` e o `fallback` fazem essa chamada guardada uma vez, quando o alvo envia ether ao
  atacante.

O contraexemplo se lê assim. O atacante arma um `withdraw` e deposita 1 wei. O primeiro ator
deposita 1 wei. O relógio avança um dia, e o atacante saca. Ao receber o pagamento, ele reentra
em `withdraw`, e o saldo dele ainda não foi zerado. O cofre paga 2 wei, mas devia só 1 ao
atacante. O primeiro ator fica sem cobertura, e `invariant_solvent` quebra.

**Redução.** O `boitata` reduz a sequência que falhou até um contraexemplo mínimo: menos passos,
valores menores, atores e passos mais simples. Esta tinha 10 passos e ficou com 5, e cada passo
restante é necessário. A linha do contraexemplo diz onde a falha apareceu: na sequência 375,
depois de 1230 passos executados.

A segunda variante quebra a propriedade:

```text
  FAILED  SavingsTest[ISavings=SavingsUncheckedFee]
          deployed: savingsUncheckedFee = SavingsUncheckedFee(lock = 86400, bps = 50)
          deployed: savingsTest = SavingsTest(s = savingsUncheckedFee)
          property falsified: SavingsTest.property_feeMonotonic
          counterexample with 1 step (seed 1, sequence 121 after 157 steps, shrunk from 1 step):
```

Os dois argumentos do contraexemplo são grandes porque o defeito só aparece com valores grandes.
Com `feeBps = 50`, a multiplicação dá a volta acima de 2²⁵⁶/50. O segundo argumento passa desse
limite, e o primeiro não. A taxa do maior sai menor, e a propriedade é falsa. Os geradores
puxam para os valores de borda (0, 1, 2, a metade e o máximo do tipo e os vizinhos deles),
para os inteiros já vistos no estado e para ordens de grandeza sorteadas (um número de bits ou uma
potência de 10), por isso acham o overflow. Na versão correta, o mesmo par reverte com `Panic(0x11)`, e o caso é descartado.

**Códigos de saída.** 0 quando tudo passa, 1 quando uma propriedade falha e 2 quando algo não pôde
rodar (parser, elaboração, implantação ou campanha inválida). O 2 tem precedência.

## 7. O contraexemplo como teste Foundry

Com `--export DIR`, cada contraexemplo vira um teste Foundry, `DIR/<arquivo>_<campanha>.t.sol`.
Num projeto Foundry (com `foundry.toml`), o teste importa o arquivo testado. Assim, ele falha
enquanto o defeito existir e serve de teste de regressão:

```sh
boitata test --export test
forge test
#   [FAIL: boitata: invariant broken: SavingsTest.invariant_solvent()] test_counterexample()
#   [FAIL: boitata: property falsified: SavingsTest.property_feeMonotonic] test_counterexample()
```

O teste não depende do forge-std. O `setUp` implanta os contratos nos mesmos endereços que o
interpretador usou e com os mesmos argumentos. O `test_counterexample` refaz os passos com
`prank`, `warp`, `roll` e `prevrandao` e termina conferindo a propriedade violada. O atacante
gerado vai impresso no teste.
- `--export-source inline` imprime o programa no teste, em vez de importá-lo. É o modo usado
  fora de um projeto Foundry.
- `--strict` compara, a cada passo, o sucesso e os dados de retorno ou de revert do EVM com os do
  interpretador.

## 8. No CI

A GitHub Action do repositório roda `boitata test`, escreve um resumo no job e envia os
contraexemplos exportados como artefato:

```yaml
- uses: luisfvieira/boitata@v0.3.0
  with:
    paths: src/Savings.sol
    args: --runs 2000
```

A Action baixa o binário da release com a versão dela (linux x86_64). A release mais recente é a
`v0.3.0`. Com `binary:`, ela usa um binário compilado no próprio workflow, como faz o CI deste
repositório (`.github/workflows/ci.yml`, job `cli`). As entradas estão em
[`action.yml`](../../action.yml).

## 9. Dicas e limites

- **Propriedades enxergam o que o teste consegue ler.** Um contrato não percorre as chaves de um
  `mapping`, por isso `invariant_solvent` soma só os saldos dos três atores. Ela não vê o saldo
  do atacante gerado. Mesmo assim, ela pega a reentrância, porque o atacante leva o ether dos
  outros. Um invariante Haskell enxerga o estado todo ([parte 2](02-haskell.md)).
- **O orçamento importa.** Um defeito que exige uma sequência longa ou uma espera precisa de mais
  sequências (`runs`) ou de passos mais longos (`max-length`). Os
  [estudos de caso](../../case-studies/) usam 10 000 sequências.
- **A semente reproduz.** Sem `--seed`, a semente é sorteada e mostrada no cabeçalho. Rodar de
  novo com ela dá a mesma saída.
- **Gás não é modelado.** Uma falha que depende de gás não aparece, e o interpretador usa fuel no
  lugar ([o que o modelo não cobre](../semantica/cap-fidelidade.tex)).
- **Tuplas** (vários retornos, desestruturação) funcionam. Numa atribuição a partir de uma tupla,
  como `(a, b) = (b, a)`, os componentes precisam ser de tipo valor (R-TUPLE-REF).

Mais exemplos: [`examples/`](../../examples/) (cada um com um contrato de teste),
[`tests/pbt/`](../../tests/pbt/) (um leilão com `warp` e uma `property_*` com argumentos) e os
[estudos de caso](../../case-studies/) (BlackJack, ERC-20 e um banco).
