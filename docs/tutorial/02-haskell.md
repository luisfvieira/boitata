# Parte 2 — A EDSL e a API Haskell

A [parte 1](01-solidity.md) testou o cofre de poupança escrito em Solidity, com propriedades em
Solidity. Esta parte escreve o mesmo cofre em Haskell, na EDSL tipada, e o testa pela API
Haskell. Ela serve para quem precisa de mais do que a linha de comando oferece:
- **contratos conferidos na compilação:** um programa da EDSL que compila em Haskell passa na
  elaboração e no type checker extraídos do Rocq;
- **variantes geradas por funções Haskell:** a versão correta e as variantes com defeito vêm da
  mesma função;
- **invariantes Haskell:** eles enxergam o estado inteiro, inclusive todas as chaves de um
  `mapping`;
- **propriedades QuickCheck:** elas podem ser escritas direto sobre a API de execução;
- **preparo programável:** um roteiro implanta os contratos, distribui saldos e faz chamadas
  antes da campanha.

O código está em
[`hs/solpbt-tutorial/src/Tutorial/Savings.hs`](../../hs/solpbt-tutorial/src/Tutorial/Savings.hs).
Os testes do pacote conferem que ele faz o que este texto diz e que os trechos abaixo são cópias
dele.

## 1. Preparação

Depois de `make -C coq` (extração do interpretador), abra o módulo no REPL:

```sh
cabal repl solpbt-tutorial
```

Para usar a EDSL num pacote seu, acrescente o diretório dele a `packages` no `cabal.project` da
raiz e dependa de `solpbt-edsl` (a EDSL), `solpbt-pbt` (o motor), `solpbt-core` (a API de
execução) e `solpbt-syntax` (o pretty-printer e o parser).

A EDSL redefine os operadores aritméticos, de comparação e lógicos com os nomes do Prelude, para
que `amount * feeBps / 10000` seja uma expressão Solidity. Por isso, um módulo que a usa esconde
esses operadores do Prelude e os importa qualificados, para as contas em Haskell:

```haskell
import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)
import qualified Prelude as P
```

A API de execução (`SolPbt.Core.World`) também tem um tipo `Address`, que colide com o tipo
Solidity `Address` da EDSL. O tutorial a importa qualificada, como `W`.

## 2. O contrato na EDSL

O nome do contrato vem de um tipo Haskell vazio, e as variantes são um tipo comum:

```haskell
-- | O tipo que dá nome ao contrato (o nome Solidity vem do nome do tipo).
data Savings

-- | A versão correta e as duas variantes com defeito do tutorial.
data Variant = Correct | Reentrant | UncheckedFee
  deriving (Eq, Show, Enum, Bounded)
```

O contrato é um bloco `contract` que declara erros, variáveis de estado, funções e o
construtor. Cada declaração devolve um *handle* usado no resto do bloco:

```haskell
savings :: Variant -> ContractDef Savings ()
savings variant = contract $ do
  locked <- customError @'[UInt256] "Locked"
  nothing <- customError @'[] "NothingToWithdraw"
  failed <- customError @'[] "TransferFailed"
  lockTime <- immutable @UInt256 public "lockTime"
  feeBps <- immutable @UInt256 public "feeBps"
  balances <- stateVar @(Mapping Address UInt256) public "balances"
  unlockAt <- stateVar @(Mapping Address UInt256) public "unlockAt"
  _ <- fn external payable "deposit" () () $ \() () -> do
    balances ! sender += msgValue
    unlockAt ! sender .= timestamp + lockTime
  fee <- fn public view "fee" (arg "amount") (arg "r") $ \amount _ ->
    if variant P.== UncheckedFee
      then unchecked (ret (amount * feeBps / 10000))
      else ret (amount * feeBps / 10000)
  _ <- fn external nonpayable "withdraw" () () $ \() () -> do
    amount <- local "amount" (balances ! sender)
    ifThen (amount == 0) $ revertWith nothing ()
    ifThen (timestamp < unlockAt ! sender) $ revertWith locked (unlockAt ! sender)
    when (variant P./= Reentrant) $ balances ! sender .= 0
    ok <- lowCallAs "ok" sender (WithValue (amount - call fee amount))
    ifThen (not ok) $ revertWith failed ()
    when (variant P.== Reentrant) $ balances ! sender .= 0
  ctor (arg "lock", arg "bps") $ \(lock, bps) -> do
    require (bps <= 10000) "taxa acima de 100%"
    lockTime .= lock
    feeBps .= bps
```

Como se lê:
- **Tipos.** `@UInt256`, `@(Mapping Address UInt256)` e `@'[UInt256]` (os parâmetros de um erro)
  são os tipos Solidity, como tipos Haskell.
- **Funções.** `fn visibilidade mutabilidade nome parâmetros retornos corpo` declara uma função.
  `arg "amount"` nomeia um parâmetro ou retorno, e `()` é a lista vazia. O corpo recebe os
  parâmetros e os retornos como expressões.
- **Comandos.** `!` indexa, `.=` e `+=` atribuem, e `local` declara uma variável local. `ifThen`,
  `revertWith`, `require` e `ret` correspondem a `if`, `revert E(...)`, `require` e `return`.
- **Chamadas.** `call fee amount` é a chamada interna `fee(amount)`.
  `lowCallAs "ok" sender (WithValue v)` é `(bool ok, ) = msg.sender.call{value: v}("")`.
- **Variantes.** A diferença entre elas é Haskell comum: um `if` escolhe o corpo de `fee`, e
  `when` escolhe se o saldo é zerado antes ou depois do pagamento. O banco dos exemplos
  ([`SolPbt.EDSL.Examples.Bank`](../../hs/solpbt-edsl/src/SolPbt/EDSL/Examples/Bank.hs)) faz o
  mesmo com a versão correta e a vulnerável.

**O que o compilador Haskell recusa.** Os índices de tipo levam as regras do MiniSol para o
compilador Haskell. Cada erro abaixo é um programa de
[`hs/solpbt-edsl/ill-typed/`](../../hs/solpbt-edsl/ill-typed/) que o CI confere que não compila:
- escrever no estado numa função `view` (`02-view-escreve-no-estado.hs`);
- ler `msg.value` numa função pública que não é `payable`
  (`03-msg-value-em-funcao-publica-nao-payable.hs`);
- misturar inteiros de larguras diferentes (`08-operandos-de-larguras-diferentes.hs`);
- atribuir a uma imutável fora do construtor (`13-immutable-fora-do-construtor.hs`);
- fazer uma chamada que altera o estado no meio de uma expressão
  (`04-chamada-que-altera-o-estado-numa-expressao.hs`), a disciplina de efeitos que torna a
  ordem de avaliação irrelevante.

O que os tipos não pegam, como dois membros com o mesmo nome, é conferido na montagem do
programa, que devolve `Left` com a mensagem. Fora isso, a propriedade da F5 vale: um programa
montado passa na elaboração e no type checker extraídos.

## 3. O Solidity impresso

O pretty-printer escreve o programa como Solidity 0.8.x:

```haskell
-- | O programa impresso como Solidity 0.8.x.
savingsSolidity :: Variant -> Either String Text
savingsSolidity variant = renderProgram <$> compileProgram [anyContract (savings variant)]
```

Na versão correta, o `withdraw` sai assim:

```solidity
    function withdraw() external {
        uint256 amount = balances[msg.sender];
        if (amount == 0) {
            revert NothingToWithdraw();
        }
        if (block.timestamp < unlockAt[msg.sender]) {
            revert Locked(unlockAt[msg.sender]);
        }
        balances[msg.sender] = 0;
        (bool ok, ) = msg.sender.call{value: amount - fee(amount)}("");
        if (!ok) {
            revert TransferFailed();
        }
    }
```

O Solidity impresso compila com o `solc` nos dois geradores de código. O CI confere isso nos
exemplos e em contratos aleatórios da EDSL. O parser lê o texto impresso de volta como o mesmo
programa.

## 4. Uma campanha

Uma campanha precisa de um mundo inicial, dos alvos (os contratos cujas funções as sequências
chamam), dos atores e dos invariantes. O mundo inicial vem de um roteiro (`SetupM`), que a
exportação para o Foundry refaz passo a passo:

```haskell
actor1 :: W.Address
actor1 = 0x10000

-- | Implanta o cofre (prazo de um dia, taxa de 0,5%) e o atacante gerado da
-- interface dele, e devolve os endereços dos dois.
savingsSetup :: Variant -> Either String ((W.Address, W.Address), Setup)
savingsSetup variant = do
  prog <- compileProgram [anyContract (savings variant)]
  atk <- attackerFor prog ["Savings"]
  let atkName = attackerName prog
  runSetup (addContracts prog [atk]) $ do
    markGenerated atkName
    mapM_ (\a -> fund a (100 P.* 10 P.^ (18 :: Int))) defaultActors
    s <- deployContract actor1 "Savings" [W.uint 86400, W.uint 50]
    k <- deployContract actor1 atkName [W.address s]
    nameAddress s "savings"
    nameAddress k "attacker"
    pure (s, k)
```

- **Atacante.** `attackerFor` escreve o atacante a partir das funções do `Savings`, o mesmo
  `BoitataAttacker` que a linha de comando gera. `markGenerated` diz à exportação para imprimi-lo
  no teste.
- **Roteiro.** `fund` dá 100 ether a cada ator, e `deployContract` implanta um contrato com os
  argumentos do construtor. `nameAddress` dá os nomes usados nos relatórios.

O invariante Haskell é uma função do mundo. Aqui, ele soma todos os saldos do `mapping`, coisa
que um contrato Solidity não consegue:

```haskell
solvent :: W.Address -> Invariant
solvent s = invariantWithSolidity "o cofre cobre todos os saldos" holds sol
  where
    holds w = maybe False (P.<= W.etherBalance s w) (sumOfMapping s "balances" w)
    sol w =
      let keys = maybe [] (map fst) (W.mappingEntries s "balances" [] w)
          owed = ["Savings(savings).balances(" <> solAddress k <> ")" | k <- keys]
      in (if null owed then "0" else intercalate " + " owed) <> " <= address(savings).balance"
```

`holds` decide se o invariante vale. `sol` é opcional (com `invariant` em vez de
`invariantWithSolidity`, ele não existe): é a forma Solidity do invariante, calculada no mundo
final com as chaves que o `mapping` tem nele, e vira a conferência final do teste Foundry
exportado.

A campanha junta tudo. Os alvos são o cofre e o atacante:

```haskell
savingsCampaign :: Variant -> Either String Campaign
savingsCampaign variant = do
  ((s, k), setup) <- savingsSetup variant
  pure (fromSetup setup [s, k] defaultActors [solvent s])
```

No REPL, `checkWithSeed` roda a campanha com uma semente, e `check` sorteia a semente:

```console
ghci> import SolPbt.PBT
ghci> Right c = savingsCampaign Reentrant
ghci> putStrLn (renderReport (checkWithSeed 1 defaultConfig { cfgRuns = 2000 } c))
```

```text
boitata: FALHOU (semente 1, sequência 519)
  invariante quebrado: o cofre cobre todos os saldos
  contraexemplo com 5 passos (a primeira sequência que falhou tinha 7 passos; 8 sequências reduzidas):
    1. ator1 → BoitataAttacker(attacker).call_deposit{value: 1}()  ⇒ ok
    2. warp +86400 s  ⇒ ok
    3. ator1 → Savings(savings).deposit{value: 1}()  ⇒ ok
    4. ator1 → BoitataAttacker(attacker).arm_withdraw()  ⇒ ok
    5. ator1 → BoitataAttacker(attacker).call_withdraw()  ⇒ ok
```

É a mesma reentrância da parte 1, achada agora pelo invariante Haskell. Na versão correta, a
campanha passa:

```text
boitata: OK — 2000 sequências, 23378 passos (28% sem sucesso), semente 1
```

`Config` tem os mesmos campos que as opções da linha de comando: `cfgRuns`, `cfgMaxLength`,
`cfgSeed`, `cfgShrinkBudget`, `cfgFailOnPanic`, `cfgDictionary`, `cfgCandidates` e
`cfgBlockSteps`. As funções `invariant_*` e `property_*` dos alvos também são conferidas numa
campanha Haskell, junto com os invariantes Haskell.

**Para o Foundry.** `exportFoundry` escreve o teste do contraexemplo, como `--export` na linha
de comando:

```haskell
savingsExport :: Variant -> Either String String
savingsExport variant = do
  c <- savingsCampaign variant
  exportFoundry defaultExport c (checkWithSeed 1 defaultConfig {cfgRuns = 2000} c)
```

O teste da variante `Reentrant` termina conferindo a forma Solidity do invariante, com as
chaves do mundo final: o primeiro ator e o atacante. Ele falha no `forge test` com
`boitata: invariante quebrado: o cofre cobre todos os saldos`. Com `defaultExport`, o programa vai
impresso no teste; `ImportFiles` o importa de arquivos. O modo estrito compara cada passo com o
interpretador.

## 5. Uma propriedade QuickCheck

A campanha não acha a taxa em `unchecked`. O saque só usa a taxa sobre o saldo, e nenhum ator
tem ether para um depósito grande o bastante para a multiplicação dar a volta. A propriedade de
monotonia da parte 1 pega o defeito. Em Haskell, ela é uma propriedade QuickCheck comum sobre a
API de execução, que chama `fee` sem transação (`query`):

```haskell
-- | @fee(x)@ chamada sem transação ('query'); 'Nothing' se reverte.
feeOf :: W.Address -> W.World -> Integer -> Maybe Integer
feeOf s w x = case W.query actor1 s "fee" [W.uint x] w of
  W.Success [W.DVal (W.VInt f)] -> Just f
  _ -> Nothing

-- | Inteiros pequenos e inteiros de 256 bits quaisquer.
genUint :: Gen Integer
genUint = oneof [choose (0, 10 P.^ (6 :: Int)), choose (0, 2 P.^ (256 :: Int) P.- 1)]

-- | Sacar mais nunca custa uma taxa menor. Um revert (overflow) descarta o caso.
prop_feeMonotonic :: W.Address -> W.World -> Property
prop_feeMonotonic s w = forAll genUint $ \a -> forAll genUint $ \b ->
  case (feeOf s w (min a b), feeOf s w (max a b)) of
    (Just lo, Just hi) -> property (lo P.<= hi)
    _ -> discard
```

O mundo vem do roteiro (`setupWorld`):

```console
ghci> import Test.QuickCheck
ghci> Right ((s, _), st) = savingsSetup UncheckedFee
ghci> quickCheck (prop_feeMonotonic s (setupWorld st))
*** Failed! Falsified (after 1 test):
...
ghci> Right ((s, _), st) = savingsSetup Correct
ghci> quickCheck (prop_feeMonotonic s (setupWorld st))
+++ OK, passed 100 tests; ... discarded.
```

Na versão correta, os pares com um valor grande revertem com `Panic(0x11)` e são descartados.

**Outros usos da API.** `SolPbt.Core.World` implanta (`deploy`), faz transações (`call`,
`callWith` com valor, `send`), consulta sem mudar o estado (`query`, `getter`), lê o storage
(`readVar`, `mappingEntries`), muda o bloco (`warp`, `roll`) e lê os eventos (`worldLog`). Toda
mudança do mundo passa por transações do interpretador extraído, o que mantém as hipóteses dos
teoremas: o programa foi aceito pelo type checker, e o estado só muda por transações.

## Para ir além

- A documentação do módulo [`SolPbt.EDSL`](../../hs/solpbt-edsl/src/SolPbt/EDSL.hs) lista os
  combinadores: structs, arrays, enums, eventos, modificadores, chamadas externas, `try`/`catch`
  e `keccak256`.
- Os exemplos de [`examples/`](../../examples/) estão reescritos na EDSL em
  [`SolPbt.EDSL.Examples`](../../hs/solpbt-edsl/src/SolPbt/EDSL/Examples/).
- As decisões estão nos ADRs da [EDSL](../decisoes/0020-f5-edsl-tipada.md), do
  [motor](../decisoes/0023-f8-motor-pbt.md) e da [linha de comando](../decisoes/0025-f10-cli.md).
