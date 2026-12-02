-- | Programas de exemplo na sintaxe concreta, escritos à mão até existir o
-- parser (F7), e as suas formas anotadas, calculadas pela elaboração extraída
-- (ADR 0010). Cada um corresponde a um arquivo de @examples/@ conferido contra
-- o solc pelo @scripts/check-corpus.py@, e os resultados esperados foram
-- confirmados no EVM por @tests/semantica/test/ExamplesM1.t.sol@,
-- @ExamplesF3b.t.sol@ e @ExamplesF11.t.sol@.
module SolPbt.Core.Examples
  ( -- * Formas anotadas
    myTokenM1
  , adoptionM1
  , myTokenM1SelfTransfer
  , myTokenM1Unchecked
  , valueTypes
  , registry
  , ledger
  , payroll
  , catalog
  , feeVault
  , timelock
  , crowdfund
  , coinFlip
    -- * Sintaxe concreta
  , myTokenM1Source
  , adoptionM1Source
    -- ** Variantes com bugs plantados (alvos do motor PBT, F8)
  , myTokenM1SelfTransferSource
  , myTokenM1UncheckedSource
    -- ** Tipos valor e operadores (primeiro incremento da F3b)
  , valueTypesSource
    -- ** Arrays, structs e enums em storage (incremento 3a da F3b)
  , registrySource
    -- ** Memória (incremento 3b da F3b)
  , ledgerSource
    -- ** Valores profundos na fronteira ABI (incremento 3c da F3b)
  , payrollSource
    -- ** Eventos e erros customizados (incremento 4 da F3b)
  , catalogSource
    -- ** Constantes e imutáveis (incremento 5 da F3b)
  , feeVaultSource
    -- ** Modificadores (incremento 6 da F3b)
  , timelockSource
    -- ** Ether e payable (incremento 7 da F3b)
  , crowdfundSource
    -- ** Chamadas externas (incremento 8a da F3b): um programa com vários contratos
  , vaultSource
  , vaultWithdraw
    -- ** receive, fallback, chamada de baixo nível e try (incremento 8b da F3b)
  , bankSource
    -- ** keccak256 (F11a)
  , coinFlipSource
  , profilesSource
  , poolSource
  , marketSource
  , ringSource
  ) where

import SolPbt.Core.Build
import SolPbt.Core.Interp

myTokenM1, adoptionM1, myTokenM1SelfTransfer, myTokenM1Unchecked, valueTypes, registry, ledger,
  payroll, catalog, feeVault, timelock, crowdfund, coinFlip :: Contract
myTokenM1 = elaborated myTokenM1Source
adoptionM1 = elaborated adoptionM1Source
myTokenM1SelfTransfer = elaborated myTokenM1SelfTransferSource
myTokenM1Unchecked = elaborated myTokenM1UncheckedSource
valueTypes = elaborated valueTypesSource
registry = elaborated registrySource
ledger = elaborated ledgerSource
payroll = elaborated payrollSource
catalog = elaborated catalogSource
feeVault = elaborated feeVaultSource
timelock = elaborated timelockSource
crowdfund = elaborated crowdfundSource
coinFlip = elaborated coinFlipSource

-- | @examples/MyTokenM1.sol@.
myTokenM1Source :: Scontract
myTokenM1Source = tokenM1 "MyTokenM1"
  [ requireMsg (ne (var "to") addressZero) "zero address"
  , decl uint256 "available" (st "balanceOf" ! var "from")
  , requireMsg (ge (var "available") (var "value")) "insufficient balance"
  , st "balanceOf" ! var "from" =: sub (var "available") (var "value")
  , st "balanceOf" ! var "to" +=: var "value"
  ]

-- | @examples/MyTokenM1SelfTransfer.sol@: @_transfer@ lê os dois saldos antes
-- de escrever, então uma transferência para si mesmo cria tokens.
myTokenM1SelfTransferSource :: Scontract
myTokenM1SelfTransferSource = tokenM1 "MyTokenM1SelfTransfer"
  [ requireMsg (ne (var "to") addressZero) "zero address"
  , decl uint256 "fromBalance" (st "balanceOf" ! var "from")
  , decl uint256 "toBalance" (st "balanceOf" ! var "to")
  , requireMsg (ge (var "fromBalance") (var "value")) "insufficient balance"
  , st "balanceOf" ! var "from" =: sub (var "fromBalance") (var "value")
  , st "balanceOf" ! var "to" =: add (var "toBalance") (var "value")
  ]

-- | @examples/MyTokenM1Unchecked.sol@: @_transfer@ não confere o saldo e
-- subtrai dentro de @unchecked@, então o saldo do remetente dá a volta.
myTokenM1UncheckedSource :: Scontract
myTokenM1UncheckedSource = tokenM1 "MyTokenM1Unchecked"
  [ requireMsg (ne (var "to") addressZero) "zero address"
  , unchecked
      [ st "balanceOf" ! var "from" -=: var "value"
      , st "balanceOf" ! var "to" +=: var "value"
      ]
  ]

-- | O MyTokenM1 com o nome e o corpo de @_transfer@ dados.
tokenM1 :: String -> [Sstmt] -> Scontract
tokenM1 name transferBody = contract name
  [ stateVar Public uint256 "totalSupply" Nothing
  , stateVar Public addressT "minter" Nothing
  , stateVar Public (mapping addressT uint256) "balanceOf" Nothing
  , stateVar Public (mapping addressT (mapping addressT uint256)) "allowance" Nothing
  ]
  [ fun "transfer" [("to", addressT), ("value", uint256)] okRet Public Nonpayable
      [ callS "_transfer" [sender, var "to", var "value"]
      , ret (litBool True)
      ]
  , fun "approve" [("spender", addressT), ("value", uint256)] okRet Public Nonpayable
      [ requireMsg (ne (var "spender") addressZero) "zero address"
      , st "allowance" ! sender ! var "spender" =: var "value"
      , ret (litBool True)
      ]
  , fun "transferFrom" [("from", addressT), ("to", addressT), ("value", uint256)]
      okRet Public Nonpayable
      [ decl uint256 "allowed" (st "allowance" ! var "from" ! sender)
      , requireMsg (ge (var "allowed") (var "value")) "insufficient allowance"
      , st "allowance" ! var "from" ! sender =: sub (var "allowed") (var "value")
      , callS "_transfer" [var "from", var "to", var "value"]
      , ret (litBool True)
      ]
  , fun "mint" [("to", addressT), ("value", uint256)] [] Public Nonpayable
      [ requireMsg (eq sender (st "minter")) "not minter"
      , callS "_mint" [var "to", var "value"]
      ]
  , fun "_transfer" [("from", addressT), ("to", addressT), ("value", uint256)] []
      Internal Nonpayable transferBody
  , fun "_mint" [("to", addressT), ("value", uint256)] [] Internal Nonpayable
      [ requireMsg (ne (var "to") addressZero) "zero address"
      , st "totalSupply" +=: var "value"
      , st "balanceOf" ! var "to" +=: var "value"
      ]
  ]
  (Just (ctor [("initialSupply", uint256)]
    [ st "minter" =: sender
    , callS "_mint" [sender, var "initialSupply"]
    ]))
  where
    okRet = [("ok", boolT)]

-- | @examples/AdoptionM1.sol@.
adoptionM1Source :: Scontract
adoptionM1Source = contract "AdoptionM1"
  [ stateVar Public (mapping uint256 addressT) "adopters" Nothing ]
  [ fun "adopt" [("petId", uint256)] [("id", uint256)] Public Nonpayable
      [ requireMsg (le (var "petId") (lit 15)) "invalid pet"
      , st "adopters" ! var "petId" =: sender
      , ret (var "petId")
      ]
  ]
  Nothing

-- | @examples/ValueTypes.sol@. As conversões implícitas (@return x@ com
-- @x : bytes2@ numa função que devolve @bytes4@) e o tipo de @v - 1@ ficam
-- por conta da elaboração.
valueTypesSource :: Scontract
valueTypesSource = contract "ValueTypes"
  [ stateVar Public i16 "last" Nothing ]
  [ pureFun "quotient" [("a", i8), ("b", i8)] i8 (divE (var "a") (var "b"))
  , pureFun "remainder" [("a", i8), ("b", i8)] i8 (modE (var "a") (var "b"))
  , pureFun "negate" [("a", i8)] i8 (neg (var "a"))
  , fun "negateUnchecked" [("a", i8)] [("", i8)] Public Pure
      [unchecked [ret (neg (var "a"))]]
  , pureFun "power" [("b", uint8), ("e", uint8)] uint8 (pow (var "b") (var "e"))
  , fun "powerUnchecked" [("b", i8), ("e", uint256)] [("", i8)] Public Pure
      [unchecked [ret (pow (var "b") (var "e"))]]
  , pureFun "shiftLeft" [("a", i16), ("n", uint8)] i16 (shl (var "a") (var "n"))
  , pureFun "shiftRight" [("a", i16), ("n", uint8)] i16 (shr (var "a") (var "n"))
  , pureFun "bitAnd" [("a", i8), ("b", i8)] i8 (bitAnd (var "a") (var "b"))
  , pureFun "bitOr" [("a", i8), ("b", i8)] i8 (bitOr (var "a") (var "b"))
  , pureFun "bitXor" [("a", i8), ("b", i8)] i8 (bitXor (var "a") (var "b"))
  , pureFun "bitNot" [("a", i8)] i8 (bitNot (var "a"))
  , pureFun "byteAt" [("x", b2), ("i", uint256)] b1 (var "x" ! var "i")
  , pureFun "widen" [("x", b2)] (bytesN 4) (var "x")
  , pureFun "narrow" [("x", b2)] b1 (conv b1 (var "x"))
  , pureFun "bytesToUint" [("x", b2)] (uintN 16) (conv (uintN 16) (var "x"))
  , pureFun "toUint16" [("a", i16)] (uintN 16) (conv (uintN 16) (var "a"))
  , pureFun "toInt8" [("a", i16)] i8 (conv i8 (var "a"))
  , pureFun "toInt256" [("a", i16)] (intN 256) (var "a")
  , pureFun "choose" [("c", boolT), ("a", uint8), ("b", uint8)] uint8
      (cond (var "c") (var "a") (var "b"))
  , fun "store" [("v", i16)] [] Public Nonpayable
      [ st "last" =: sub (var "v") (lit 1) ]
  ]
  Nothing
  where
    i8 = intN 8
    i16 = intN 16
    b1 = bytesN 1
    b2 = bytesN 2
    -- Função pública pura com um retorno sem nome: @return e@.
    pureFun f ps t e = fun f ps [("", t)] Public Pure [ret e]

-- | @examples/Registry.sol@: um array dinâmico de structs (com um array fixo
-- dentro), um enum, ponteiros de storage, push/pop/delete, cópia de storage
-- para storage e getters.
registrySource :: Scontract
registrySource = contractT "Registry"
  [ struct "Task"
      [("id", uintN 32), ("owner", addressT), ("status", named "Status"), ("scores", arrayOf uint8 3)]
  ]
  [ enum "Status" ["Open", "Done", "Cancelled"] ]
  [ stateVar Public (dynArray (named "Task")) "tasks" Nothing
  , stateVar Internal (mapping addressT (dynArray uint256)) "owned" Nothing
  , stateVar Public (arrayOf (uintN 16) 4) "slots" Nothing
  , stateVar Public (uintN 32) "nextId" Nothing
  ]
  [ fun "add" [] [("", uint256)] Public Nonpayable
      [ push0 (st "tasks")
      , decl (named "Task") "t" (st "tasks" ! lastIndex)
      , field (var "t") "id" =: st "nextId"
      , field (var "t") "owner" =: sender
      , st "nextId" +=: lit 1
      , push (st "owned" ! sender) lastIndex
      , ret lastIndex
      ]
  , fun "finish" [("i", uint256)] [] Public Nonpayable
      [ decl (named "Task") "t" (st "tasks" ! var "i")
      , requireMsg (eq (field (var "t") "owner") sender) "not owner"
      , requireMsg (eq (field (var "t") "status") (enumVal "Status" "Open")) "not open"
      , field (var "t") "status" =: enumVal "Status" "Done"
      ]
  , fun "score" [("i", uint256), ("k", uint256), ("v", uint8)] [] Public Nonpayable
      [ field (task "i") "scores" ! var "k" =: var "v" ]
  , fun "scoreOf" [("i", uint256), ("k", uint256)] [("", uint8)] Public View
      [ ret (field (task "i") "scores" ! var "k") ]
  , fun "setStatus" [("i", uint256), ("s", uint8)] [] Public Nonpayable
      [ field (task "i") "status" =: conv (named "Status") (var "s") ]
  , fun "statusOf" [("i", uint256)] [("", named "Status")] Public View
      [ ret (field (task "i") "status") ]
  , fun "removeLast" [] [] Public Nonpayable [pop (st "tasks")]
  , fun "clear" [("i", uint256)] [] Public Nonpayable [delete (task "i")]
  , fun "copy" [("from", uint256), ("to", uint256)] [] Public Nonpayable
      [ task "to" =: task "from" ]
  , fun "count" [] [("", uint256)] Public View [ret (lengthE (st "tasks"))]
  , fun "ownedCount" [("who", addressT)] [("", uint256)] Public View
      [ ret (lengthE (st "owned" ! var "who")) ]
  , fun "setSlot" [("i", uint256), ("v", uintN 16)] [] Public Nonpayable
      [ st "slots" ! var "i" =: var "v" ]
  ]
  Nothing
  where
    lastIndex = sub (lengthE (st "tasks")) (lit 1)
    task i = st "tasks" ! var i

-- | @examples/Ledger.sol@: memória (incremento 3b da F3b, ADR 0012).
ledgerSource :: Scontract
ledgerSource = contractT "Ledger"
  [ struct "Entry" [("who", addressT), ("amount", uintN 64), ("tags", arrayOf uint8 2)] ]
  []
  [ stateVar Internal (dynArray entry) "entries" Nothing
  , stateVar Internal entry "best" Nothing
  ]
  [ fun "make" [("amount", uintN 64), ("tag", uint8)] [("e", memory entry)] Internal View
      [ field (var "e") "who" =: sender
      , field (var "e") "amount" =: var "amount"
      , field (var "e") "tags" ! lit 0 =: var "tag"
      ]
  , fun "record" [("amount", uintN 64), ("tag", uint8)] [] Public Nonpayable
      [ decl (memory entry) "e" (callE "make" [var "amount", var "tag"])
      , push (st "entries") (var "e")
      , ifThen (gt (field (var "e") "amount") (field (st "best") "amount"))
          [ st "best" =: var "e" ]
      ]
  , fun "total" [] [("sum", uint256)] Public View
      [ decl (memory (dynArray entry)) "all" (st "entries")
      , decl uint256 "i" (lit 0)
      , while (lt (var "i") (lengthE (var "all")))
          [ var "sum" +=: field (var "all" ! var "i") "amount"
          , var "i" +=: lit 1
          ]
      ]
  , fun "bump" [("e", memory entry), ("by", uintN 64)] [] Internal Pure
      [ field (var "e") "amount" +=: var "by" ]
  , fun "boosted" [("i", uint256), ("by", uintN 64)] [("", uintN 64)] Public View
      [ decl (memory entry) "e" (st "entries" ! var "i")
      , callS "bump" [var "e", var "by"]
      , ret (field (var "e") "amount")
      ]
  , fun "amountOf" [("i", uint256)] [("", uintN 64)] Public View
      [ ret (field (st "entries" ! var "i") "amount") ]
  , fun "tagSum" [("n", uint256)] [("s", uint256)] Public View
      [ decl (memory (dynArray uint8)) "tags" (new uint8 (var "n"))
      , decl uint256 "i" (lit 0)
      , while (andE (lt (var "i") (var "n")) (lt (var "i") (lengthE (st "entries"))))
          [ var "tags" ! var "i" =: field (st "entries" ! var "i") "tags" ! lit 0
          , var "i" +=: lit 1
          ]
      , var "i" =: lit 0
      , while (lt (var "i") (lengthE (var "tags")))
          [ var "s" +=: var "tags" ! var "i"
          , var "i" +=: lit 1
          ]
      ]
  , fun "aliasing" [("a", uintN 64)] [("", uintN 64)] Public Pure
      [ decl0 (memory (arrayOf uint8 2)) "t"
      , var "t" ! lit 0 =: lit 7
      , decl (memory entry) "x" (structE "Entry" [addressZero, var "a", var "t"])
      , decl (memory entry) "y" (var "x")
      , field (var "y") "amount" +=: lit 1
      , var "t" ! lit 1 =: lit 9
      , delete (field (var "y") "tags")
      , ret (add (add (field (var "x") "amount") (field (var "x") "tags" ! lit 0))
                 (var "t" ! lit 1))
      ]
  , fun "bestAmount" [] [("", uintN 64)] Public View [ ret (field (st "best") "amount") ]
  , fun "bestWho" [] [("", addressT)] Public View [ ret (field (st "best") "who") ]
  , fun "resetBest" [] [] Public Nonpayable [ delete (st "best") ]
  , fun "count" [] [("", uint256)] Public View [ ret (lengthE (st "entries")) ]
  ]
  Nothing
  where
    entry = named "Entry"

-- | @examples/Payroll.sol@: parâmetros e retornos em memória em funções públicas e no
-- construtor, e o getter de uma struct com um campo struct (ADR 0013).
payrollSource :: Scontract
payrollSource = contractT "Payroll"
  [ struct "Payment" [("to", addressT), ("amount", u64)]
  , struct "Stats"
      [("batches", uintN 32), ("paid", u64), ("last", payment), ("history", dynArray u64)]
  ]
  []
  [ stateVar Public (mapping addressT u64) "balanceOf" Nothing
  , stateVar Public (named "Stats") "stats" Nothing
  ]
  [ fun "pay" [("p", memory payment)] [] Internal Nonpayable
      [ st "balanceOf" ! field (var "p") "to" +=: field (var "p") "amount"
      , field (st "stats") "paid" +=: field (var "p") "amount"
      , field (st "stats") "last" =: var "p"
      , push (field (st "stats") "history") (field (var "p") "amount")
      ]
  , fun "payBatch" [("ps", memory (dynArray payment))] [("total", u64)] Public Nonpayable
      [ decl uint256 "i" (lit 0)
      , while (lt (var "i") (lengthE (var "ps")))
          [ callS "pay" [var "ps" ! var "i"]
          , var "total" +=: field (var "ps" ! var "i") "amount"
          , var "i" +=: lit 1
          ]
      , field (st "stats") "batches" +=: lit 1
      ]
  , fun "split" [("tos", memory (dynArray addressT)), ("amount", u64)]
      [("ps", memory (dynArray payment))] Public Nonpayable
      [ var "ps" =: new payment (lengthE (var "tos"))
      , decl u64 "share" (divE (var "amount") (conv u64 (lengthE (var "tos"))))
      , decl uint256 "i" (lit 0)
      , while (lt (var "i") (lengthE (var "tos")))
          [ var "ps" ! var "i" =: structE "Payment" [var "tos" ! var "i", var "share"]
          , callS "pay" [var "ps" ! var "i"]
          , var "i" +=: lit 1
          ]
      ]
  , fun "lastPayment" [] [("", memory payment)] Public View
      [ ret (field (st "stats") "last") ]
  , fun "history" [] [("", memory (dynArray u64))] Public View
      [ ret (field (st "stats") "history") ]
  , fun "pick" [("xs", memory (dynArray u64)), ("idx", memory (arrayOf uint8 2))]
      [("out", memory (arrayOf u64 2))] Public Pure
      [ var "out" ! lit 0 =: var "xs" ! (var "idx" ! lit 0)
      , var "out" ! lit 1 =: var "xs" ! (var "idx" ! lit 1)
      ]
  ]
  (Just (ctor [("first", memory payment)] [ callS "pay" [var "first"] ]))
  where
    payment = named "Payment"
    u64 = uintN 64

-- | @examples/Catalog.sol@: eventos com structs e arrays (um array indexed),
-- um evento no construtor, erros customizados com struct e @require@ com erro
-- customizado.
catalogSource :: Scontract
catalogSource = withEvents
  [ event "Created" [(addressT, True), (u64, False)]
  , event "Registered" [(addressT, True), (u32, True), (entry, False)]
  , event "Batch" [(dynArray u32, True), (u64, False)]
  ]
  [ customError "TooLarge" [entry, u64]
  , customError "Unknown" [u32]
  , customError "NotOwner" [addressT, addressT]
  ]
  $ contractT "Catalog"
  [ struct "Entry" [("owner", addressT), ("value", u64)] ]
  []
  [ stateVar Public u64 "limit" Nothing
  , stateVar Public u32 "count" Nothing
  , stateVar Public (mapping u32 entry) "entries" Nothing
  ]
  [ fun "register" [("value", u64)] [("id", u32)] Public Nonpayable
      [ decl (memory entry) "e" (structE "Entry" [sender, var "value"])
      , ifThen (gt (var "value") (st "limit")) [revertE "TooLarge" [var "e", st "limit"]]
      , st "count" +=: lit 1
      , var "id" =: st "count"
      , st "entries" ! var "id" =: var "e"
      , emit "Registered" [sender, var "id", var "e"]
      ]
  , fun "update" [("id", u32), ("value", u64)] [] Public Nonpayable
      [ decl entry "e" (st "entries" ! var "id")
      , requireE (ne (field (var "e") "owner") addressZero) "Unknown" [var "id"]
      , requireE (eq (field (var "e") "owner") sender) "NotOwner"
          [sender, field (var "e") "owner"]
      , field (var "e") "value" =: var "value"
      , emit "Registered" [sender, var "id", var "e"]
      ]
  , fun "registerMany" [("values", memory (dynArray u64))] [("total", u64)] Public Nonpayable
      [ decl (memory (dynArray u32)) "ids" (new u32 (lengthE (var "values")))
      , decl uint256 "i" (lit 0)
      , while (lt (var "i") (lengthE (var "values")))
          [ decl u32 "id" (callE "register" [var "values" ! var "i"])
          , var "ids" ! var "i" =: var "id"
          , var "total" +=: var "values" ! var "i"
          , var "i" +=: lit 1
          ]
      , emit "Batch" [var "ids", var "total"]
      ]
  ]
  (Just (ctor [("limit_", u64)]
    [ st "limit" =: var "limit_"
    , emit "Created" [sender, var "limit_"]
    ]))
  where
    entry = named "Entry"
    u32 = uintN 32
    u64 = uintN 64

-- | @examples/FeeVault.sol@: uma constante pública, constantes que dependem de
-- outras (uma divisão avaliada na compilação), uma constante num bloco
-- @unchecked@ e imutáveis atribuídas no construtor (uma delas de novo num
-- desvio) ou com inicializador.
feeVaultSource :: Scontract
feeVaultSource = withEvents
  [ event "Deposited" [(addressT, True), (u64, False), (u64, False)] ]
  [ customError "FeeTooHigh" [u16, u16]
  , customError "BelowMinimum" [u64]
  , customError "OverCap" [u64, u64]
  ]
  $ contract "FeeVault"
  [ constant Public u16 "BPS" (lit 10000)
  , constant Internal u16 "MAX_FEE" (divE (var "BPS") (lit 20))
  , constant Internal u64 "CAP" (pow (lit 2) (lit 40))
  , constant Internal u64 "MIN_DEPOSIT" (shr (var "CAP") (lit 30))
  , immutable Public addressT "owner" Nothing
  , immutable Public u16 "fee" Nothing
  , immutable Public u64 "cap" Nothing
  , immutable Public uint256 "deployedAt" (Just timestamp)
  , stateVar Public (mapping addressT u64) "balances" Nothing
  , stateVar Public u64 "collected" Nothing
  , stateVar Public u64 "total" Nothing
  ]
  [ fun "quote" [("amount", u64)] [("", u64)] Public View
      [ ret (conv u64 (divE (mul (conv uint256 (var "amount")) (st "fee")) (var "BPS"))) ]
  , fun "deposit" [("amount", u64)] [] Public Nonpayable
      [ ifThen (lt (var "amount") (var "MIN_DEPOSIT")) [revertE "BelowMinimum" [var "amount"]]
      , decl u64 "f" (callE "quote" [var "amount"])
      , ifThen (gt (add (st "total") (var "amount")) (st "cap"))
          [revertE "OverCap" [add (st "total") (var "amount"), st "cap"]]
      , st "balances" ! sender +=: sub (var "amount") (var "f")
      , st "collected" +=: var "f"
      , st "total" +=: var "amount"
      , emit "Deposited" [sender, sub (var "amount") (var "f"), var "f"]
      ]
  , fun "withdrawFees" [] [("amount", u64)] Public Nonpayable
      [ requireMsg (eq sender (st "owner")) "not owner"
      , var "amount" =: st "collected"
      , st "collected" =: lit 0
      ]
  , fun "wrapped" [] [("", u16)] Public Pure
      [ unchecked [ ret (mul (var "BPS") (lit 7)) ] ]
  ]
  (Just (ctor [("fee_", u16), ("cap_", u64)]
    [ ifThen (gt (var "fee_") (var "MAX_FEE")) [revertE "FeeTooHigh" [var "fee_", var "MAX_FEE"]]
    , st "owner" =: sender
    , st "fee" =: var "fee_"
    , st "cap" =: var "CAP"
    , ifThen (andE (ne (var "cap_") (lit 0)) (lt (var "cap_") (var "CAP")))
        [ st "cap" =: var "cap_" ]
    ]))
  where
    u16 = uintN 16
    u64 = uintN 64

-- | @examples/Timelock.sol@: guardas com erros customizados, uma trava em volta
-- do @_@, código depois do @_@ que roda mesmo quando o corpo faz @return@, um
-- @return@ no modificador que pula o corpo, uma local do modificador que
-- sobrevive ao corpo, um modificador numa função interna e outro no
-- construtor.
timelockSource :: Scontract
timelockSource = withModifiers
  [ modifier "onlyOwner" []
      [ ifThen (ne sender (st "owner")) [revertE "NotOwner" [sender]], placeholder ]
  , modifier "whenNotPaused" []
      [ ifThen (st "paused") [revertE "Paused" []], placeholder ]
  , modifier "nonReentrant" []
      [ requireMsg (notE (st "locked")) "reentrant"
      , st "locked" =: litBool True
      , placeholder
      , st "locked" =: litBool False
      ]
  , modifier "counted" [] [ placeholder, st "ops" +=: lit 1 ]
  , modifier "skipZero" [("amount", uint256)]
      [ ifThen (eq (var "amount") (lit 0)) [ret0], placeholder ]
  , modifier "changesTotal" [("amount", uint256), ("up", boolT)]
      [ decl uint256 "before" (st "total")
      , placeholder
      , ifS (var "up")
          [requireMsg (eq (st "total") (add (var "before") (var "amount"))) "total"]
          [requireMsg (eq (add (st "total") (var "amount")) (var "before")) "total"]
      ]
  , modifier "validDelay" [("d", u64)]
      [ requireMsg (le (var "d") (lit 1000000)) "delay", placeholder ]
  ]
  $ withEvents
  [ event "Deposited" [(addressT, True), (uint256, False), (uint256, False)]
  , event "Withdrawn" [(addressT, True), (uint256, False)]
  ]
  [ customError "NotOwner" [addressT]
  , customError "Paused" []
  , customError "TooEarly" [uint256, uint256]
  ]
  $ contract "Timelock"
  [ stateVar Public addressT "owner" (Just sender)
  , stateVar Public boolT "paused" Nothing
  , stateVar Private boolT "locked" Nothing
  , stateVar Public u64 "delay" Nothing
  , stateVar Public (mapping addressT uint256) "balances" Nothing
  , stateVar Public (mapping addressT uint256) "unlockAt" Nothing
  , stateVar Public uint256 "total" Nothing
  , stateVar Public uint256 "ops" Nothing
  ]
  [ mods [ ("whenNotPaused", []), ("nonReentrant", []), ("skipZero", [var "amount"])
         , ("changesTotal", [var "amount", litBool True]), ("counted", []) ]
    $ fun "deposit" [("amount", uint256)] [("unlock", uint256)] External Nonpayable
      [ var "unlock" =: add timestamp (st "delay")
      , st "balances" ! sender +=: var "amount"
      , st "unlockAt" ! sender =: var "unlock"
      , st "total" +=: var "amount"
      , emit "Deposited" [sender, var "amount", var "unlock"]
      ]
  , mods [("whenNotPaused", []), ("nonReentrant", []), ("counted", [])]
    $ fun "withdraw" [] [("amount", uint256)] External Nonpayable
      [ var "amount" =: (st "balances" ! sender)
      , ifThen (eq (var "amount") (lit 0)) [ret (lit 0)]
      , ifThen (lt timestamp (st "unlockAt" ! sender))
          [revertE "TooEarly" [timestamp, st "unlockAt" ! sender]]
      , callS "debit" [sender, var "amount"]
      , emit "Withdrawn" [sender, var "amount"]
      ]
  , mods [("changesTotal", [var "amount", litBool False])]
    $ fun "debit" [("who", addressT), ("amount", uint256)] [] Internal Nonpayable
      [ st "balances" ! var "who" -=: var "amount"
      , st "total" -=: var "amount"
      ]
  , mods [("onlyOwner", [])]
    $ fun "setPaused" [("p", boolT)] [] External Nonpayable [ st "paused" =: var "p" ]
  , mods [("onlyOwner", []), ("validDelay", [var "d"])]
    $ fun "setDelay" [("d", u64)] [] External Nonpayable [ st "delay" =: var "d" ]
  ]
  (Just (ctorMods [("validDelay", [var "delay_"])] (ctor [("delay_", u64)]
    [ st "delay" =: var "delay_" ])))
  where
    u64 = uintN 64

-- | @examples/Crowdfund.sol@: construtor @payable@, uma imutável
-- @address payable@, funções @payable@ (uma com modificador), uma função
-- interna que lê @msg.value@, @address(this).balance@ e saldos de outras
-- contas.
crowdfundSource :: Scontract
crowdfundSource = withModifiers
  [ modifier "open" []
      [ ifThen (ge timestamp (st "deadline")) [revertE "Closed" [timestamp, st "deadline"]]
      , placeholder ]
  ]
  $ withEvents
  [ event "Contributed" [(addressT, True), (uint256, False), (uint256, False)] ]
  [ customError "Closed" [uint256, uint256]
  , customError "TooSmall" [uint256, uint256]
  ]
  $ contract "Crowdfund"
  [ constant Public uint256 "MIN" (lit 10)
  , immutable Public addressPayable "beneficiary" Nothing
  , immutable Public uint256 "goal" Nothing
  , immutable Public uint256 "deadline" Nothing
  , stateVar Public uint256 "seed" Nothing
  , stateVar Public uint256 "raised" Nothing
  , stateVar Public (mapping addressT uint256) "contributions" Nothing
  ]
  [ mods [("open", [])] $ fun "contribute" [] [("", uint256)] External Payable
      [ ifThen (lt msgValue (var "MIN")) [revertE "TooSmall" [msgValue, var "MIN"]]
      , callS "credit" [sender]
      , ret (st "raised")
      ]
  , mods [("open", [])] $ fun "contributeFor" [("who", addressT)] [] External Payable
      [ ifThen (lt msgValue (var "MIN")) [revertE "TooSmall" [msgValue, var "MIN"]]
      , callS "credit" [var "who"]
      ]
  , fun "credit" [("who", addressT)] [] Internal Nonpayable
      [ st "contributions" ! var "who" +=: msgValue
      , st "raised" +=: msgValue
      , emit "Contributed" [var "who", msgValue, st "raised"]
      ]
  , fun "reached" [] [("", boolT)] Public View [ ret (ge (st "raised") (st "goal")) ]
  , fun "held" [] [("", uint256)] External View [ ret (balanceE self) ]
  , fun "balanceOf" [("a", addressT)] [("", uint256)] External View [ ret (balanceE (var "a")) ]
  , fun "isBeneficiary" [("a", addressT)] [("", boolT)] External View
      [ ret (eq (var "a") (st "beneficiary")) ]
  , fun "payee" [] [("", addressPayable)] External View [ ret (payableE sender) ]
  , fun "status" [] [("", uint256)] External View
      [ ifThen (callE "reached" []) [ret (lit 2)]
      , ret (cond (lt timestamp (st "deadline")) (lit 1) (lit 0))
      ]
  ]
  (Just (payableCtor (ctor [("beneficiary_", addressPayable), ("goal_", uint256), ("duration", uint256)]
    [ st "beneficiary" =: var "beneficiary_"
    , st "goal" =: var "goal_"
    , st "deadline" =: add timestamp (var "duration")
    , st "seed" =: msgValue
    ])))

-- | @examples/CoinFlip.sol@ (ADR 0026): commit-reveal com
-- @keccak256(abi.encodePacked(...))@, uma constante @keccak256(abi.encode(1))@
-- e o vencedor pelo hash dos dois segredos.
coinFlipSource :: Scontract
coinFlipSource = withModifiers
  [ modifier "onlyPlayer" []
      [ ifThen (andE (ne sender (st "alice")) (ne sender (st "bob"))) [revertE "NotPlayer" [sender]]
      , placeholder ]
  ]
  $ withEvents
  [ event "Committed" [(addressT, True), (b32, False)]
  , event "Revealed" [(addressT, True), (uint256, False)] ]
  [ customError "NotPlayer" [addressT]
  , customError "BadReveal" [addressT]
  , customError "Pending" []
  ]
  $ contract "CoinFlip"
  [ constant Public b32 "DOMAIN" (keccakE [lit 1])
  , immutable Public addressT "alice" Nothing
  , immutable Public addressT "bob" Nothing
  , stateVar Public (mapping addressT b32) "commitments" Nothing
  , stateVar Public (mapping addressT uint256) "secrets" Nothing
  , stateVar Public (mapping addressT boolT) "revealed" Nothing
  ]
  [ fun "commitmentOf" [("secret", uint256), ("salt", b32), ("who", addressT)] [("", b32)] Public Pure
      [ ret (keccakPackedE [var "DOMAIN", var "secret", var "salt", var "who"]) ]
  , mods [("onlyPlayer", [])] $ fun "commit" [("c", b32)] [] External Nonpayable
      [ requireMsg (eq (st "commitments" ! sender) (conv b32 (lit 0))) "already committed"
      , st "commitments" ! sender =: var "c"
      , emit "Committed" [sender, var "c"]
      ]
  , mods [("onlyPlayer", [])] $ fun "reveal" [("secret", uint256), ("salt", b32)] [] External Nonpayable
      [ ifThen (ne (callE "commitmentOf" [var "secret", var "salt", sender]) (st "commitments" ! sender))
          [revertE "BadReveal" [sender]]
      , requireMsg (notE (st "revealed" ! sender)) "already revealed"
      , st "secrets" ! sender =: var "secret"
      , st "revealed" ! sender =: litBool True
      , emit "Revealed" [sender, var "secret"]
      ]
  , fun "winner" [] [("", addressT)] External View
      [ ifThen (orE (notE (st "revealed" ! st "alice")) (notE (st "revealed" ! st "bob")))
          [revertE "Pending" []]
      , decl uint256 "bit"
          (modE (conv uint256 (keccakE [st "secrets" ! st "alice", st "secrets" ! st "bob"])) (lit 2))
      , ret (cond (eq (var "bit") (lit 0)) (st "alice") (st "bob"))
      ]
  ]
  (Just (ctor [("a", addressT), ("b", addressT)]
    [ st "alice" =: var "a"
    , st "bob" =: var "b"
    ]))
  where
    b32 = bytesN 32

-- | @examples/Profiles.sol@ (F13a, ADR 0031), sem o contrato de teste:
-- @Profiles@ e @Prober@, que chama @Profiles.fail@ dentro de um @try@. Crie o
-- mundo com 'SolPbt.Core.World.newWorldFromSource'.
profilesSource :: Sprogram
profilesSource =
  programOf
  [ withEvents [event "Registered" [(addressT, True), (stringT, True), (stringT, False)]]
      [customError "NameTaken" [stringT, addressT]]
    $ contractT "Profiles"
      [struct "Profile" [("name", stringT), ("bio", stringT), ("updates", uintN 32)]] []
      [ constant Public stringT "VERSION" (litStr "profiles-1")
      , stateVar Public stringT "lastName" Nothing
      , stateVar Public (mapping addressT (named "Profile")) "profiles" Nothing
      , stateVar Public (mapping stringT addressT) "ownerOf" Nothing
      , stateVar Public (dynArray stringT) "names" Nothing
      ]
      [ fun "register" [("name", str), ("bio", str)] [] Public Nonpayable
          [ decl addressT "current" (st "ownerOf" ! var "name")
          , ifThen (ne (var "current") addressZero) [revertE "NameTaken" [var "name", var "current"]]
          , st "ownerOf" ! field mine "name" =: addressZero
          , mine =: structE "Profile" [var "name", var "bio", add (field mine "updates") (lit 1)]
          , st "ownerOf" ! var "name" =: sender
          , push (st "names") (var "name")
          , st "lastName" =: var "name"
          , emit "Registered" [sender, var "name", var "bio"]
          ]
      , fun "clear" [] [] Public Nonpayable
          [ st "ownerOf" ! field mine "name" =: addressZero
          , delete mine
          ]
      , fun "nameOf" [("who", addressT)] [("", str)] Public View
          [ret (field (st "profiles" ! var "who") "name")]
      , fun "count" [] [("", uint256)] Public View [ret (lengthE (st "names"))]
      , fun "check" [("who", addressT), ("reason", str)] [] Public View
          [requireMsgE (eq (st "ownerOf" ! field (st "profiles" ! var "who") "name") (var "who"))
             (var "reason")]
      , fun "fail" [("reason", str)] [] Public Pure [revertMsgE (var "reason")]
      ]
      Nothing
  , contract "Prober"
      [ stateVar Public (named "Profiles") "target" Nothing
      , stateVar Public stringT "lastError" Nothing ]
      [ fun "probe" [("reason", str)] [] Public Nonpayable
          [ tryCall (st "target") "fail" Nothing [var "reason"] [] [st "lastError" =: litStr ""]
              noCatch {catchError = Just (Just "why", [st "lastError" =: var "why"])} ]
      ]
      (Just (ctor [("t", named "Profiles")] [st "target" =: var "t"]))
  ]
  where
    str = memory stringT
    mine = st "profiles" ! sender

-- | @examples/Vault.sol@ (ADR 0018): a interface @IReceiver@, o cofre e dois
-- clientes, @Saver@ e @Attacker@. É um programa com vários contratos e uma
-- interface; crie o mundo com 'SolPbt.Core.World.newWorldFromSource'.
vaultSource :: Sprogram
vaultSource =
  programOf
  [ interface "IReceiver" [extFun "onWithdraw" [("amount", uint256)] [] Payable]
  , withEvents [event "Withdrawn" [(addressT, True), (uint256, False)]]
      [customError "Insufficient" [uint256, uint256]]
    $ contract "Vault"
      [ stateVar Public (mapping addressT uint256) "balances" Nothing
      , stateVar Public uint256 "totalDeposits" Nothing ]
      [ fun "deposit" [] [] External Payable
          [ st "balances" ! sender +=: msgValue
          , st "totalDeposits" +=: msgValue ]
      , vaultWithdraw
          [ st "balances" ! sender =: sub (var "b") (var "amount")
          , st "totalDeposits" -=: var "amount"
          , extSV (conv (named "IReceiver") sender) "onWithdraw" (var "amount") [var "amount"] ]
      , fun "held" [] [("", uint256)] External View [ret (balanceE self)] ]
      Nothing
  , contract "Saver"
      [ immutable Public (named "Vault") "vault" Nothing
      , stateVar Public uint256 "received" Nothing ]
      [ fun "save" [] [] External Payable [extSV (st "vault") "deposit" msgValue []]
      , fun "take" [("amount", uint256)] [] External Nonpayable
          [extS (st "vault") "withdraw" [var "amount"]]
      , fun "onWithdraw" [("amount", uint256)] [] External Payable
          [st "received" +=: msgValue]
      , fun "saved" [] [("", uint256)] External View
          [ret (extCall (st "vault") "balances" [self])]
      , fun "savedViaThis" [] [("", uint256)] External View
          [ret (extCall thisE "saved" [])] ]
      (Just (ctor [("v", named "Vault")] [st "vault" =: var "v"]))
  , contract "Attacker"
      [ immutable Public (named "Vault") "vault" Nothing
      , stateVar Public uint256 "reentries" Nothing
      , stateVar Public uint256 "stolen" Nothing ]
      [ fun "attack" [] [] External Payable
          [ extSV (st "vault") "deposit" msgValue []
          , extS (st "vault") "withdraw" [msgValue] ]
      , fun "onWithdraw" [("amount", uint256)] [] External Payable
          [ st "stolen" +=: msgValue
          , ifThen (eq (st "reentries") (lit 0))
              [ st "reentries" +=: lit 1
              , extS (st "vault") "withdraw" [var "amount"] ] ] ]
      (Just (ctor [("v", named "Vault")] [st "vault" =: var "v"]))
  ]

-- | @Vault.withdraw@, com o trecho depois da verificação do saldo dado: no
-- exemplo, os efeitos e depois o pagamento; o motor PBT testa a ordem
-- trocada (hs/solpbt-pbt/test).
vaultWithdraw :: [Sstmt] -> Sfun_decl
vaultWithdraw rest = fun "withdraw" [("amount", uint256)] [] External Nonpayable
  ( [ decl uint256 "b" (st "balances" ! sender)
    , ifThen (lt (var "b") (var "amount")) [revertE "Insufficient" [var "b", var "amount"]] ]
    <> rest
    <> [emit "Withdrawn" [sender, var "amount"]] )

-- | @examples/Bank.sol@ (ADR 0019): a interface @IBank@, o banco correto, o
-- banco vulnerável (zera o saldo depois da chamada de baixo nível) e o
-- atacante, que reentra a partir de @receive@.
bankSource :: Sprogram
bankSource =
  programOf
  [ interface "IBank" [extFun "deposit" [] [] Payable, extFun "withdraw" [] [] Nonpayable]
  , bank "Bank" True
  , bank "VulnerableBank" False
  , withReceive
      [ ifThen (andE (ge (balanceE (conv addressT (st "bank"))) msgValue)
                     (lt (st "reentries") (var "MAX_REENTRIES")))
          [ st "reentries" +=: lit 1
          , extS (st "bank") "withdraw" [] ] ]
    $ contract "Attacker"
      [ immutable Public (named "IBank") "bank" Nothing
      , stateVar Public uint256 "reentries" Nothing
      , constant Public uint256 "MAX_REENTRIES" (lit 10) ]
      [ fun "attack" [] [] Public Payable
          [ extSV (st "bank") "deposit" msgValue []
          , extS (st "bank") "withdraw" [] ] ]
      (Just (ctor [("target", named "IBank")] [st "bank" =: var "target"]))
  ]
  where
    bank n safe = withEvents
      [ event "Deposit" [(addressT, True), (uint256, False)]
      , event "Withdrawal" [(addressT, True), (uint256, False)] ]
      [customError "NothingToWithdraw" [], customError "TransferFailed" []]
      $ contract n [stateVar Public (mapping addressT uint256) "balances" Nothing]
        [ fun "deposit" [] [] Public Payable
            [ st "balances" ! sender +=: msgValue
            , emit "Deposit" [sender, msgValue] ]
        , fun "withdraw" [] [] Public Nonpayable
            ( [ decl uint256 "amount" (st "balances" ! sender)
              , ifThen (eq (var "amount") (lit 0)) [revertE "NothingToWithdraw" []] ]
              <> [st "balances" ! sender =: lit 0 | safe]
              <> [ lowCall (LtDecl "ok") sender (Just (var "amount"))
                 , ifThen (notE (var "ok")) [revertE "TransferFailed" []] ]
              <> [st "balances" ! sender =: lit 0 | not safe]
              <> [emit "Withdrawal" [sender, var "amount"]] ) ]
        Nothing

-- | @examples/Pool.sol@ (F13b, ADR 0032): funções com vários retornos,
-- desestruturação de chamadas internas e externas e de tuplas, componentes
-- omitidos e @return@ de tupla.
poolSource :: Sprogram
poolSource =
  programOf
  [ withEvents [event "Swapped" [(addressT, True), (uint256, False), (uint256, False), (boolT, False)]]
      [customError "Empty" [], customError "TooLarge" [uint256]]
    $ contractT "Pool"
      [struct "Position" [("shares", uint256), ("since", u32)]] []
      [ stateVar Public u112 "reserveA" Nothing
      , stateVar Public u112 "reserveB" Nothing
      , stateVar Public u32 "lastUpdate" Nothing
      , stateVar Public uint256 "kLast" Nothing
      , stateVar Public uint256 "totalShares" Nothing
      , stateVar Public (mapping addressT (named "Position")) "positions" Nothing
      ]
      [ fun "getReserves" [] [("", u112), ("", u112), ("", u32)] Public View
          [retTup [st "reserveA", st "reserveB", st "lastUpdate"]]
      , fun "ordered" [("aToB", boolT)] [("rIn", uint256), ("rOut", uint256)] Internal View
          [ declTup [Just ("a", u112), Just ("b", u112), Nothing] (tupCall (callE "getReserves" []))
          , assignTup [Just "rIn", Just "rOut"] (tupList [var "a", var "b"])
          , ifThen (notE (var "aToB")) [assignTup [Just "rIn", Just "rOut"] (tupList [var "rOut", var "rIn"])]
          ]
      , fun "quote" [("amountIn", uint256), ("aToB", boolT)] [("amountOut", uint256), ("fee", uint256)]
          Public View
          [ declTup [Just ("rIn", uint256), Just ("rOut", uint256)] (tupCall (callE "ordered" [var "aToB"]))
          , ifThen (orE (eq (var "rIn") (lit 0)) (eq (var "rOut") (lit 0))) [revertE "Empty" []]
          , var "fee" =: divE (mul (var "amountIn") (lit 3)) (lit 1000)
          , var "amountOut" =: divE (mul (sub (var "amountIn") (var "fee")) (var "rOut"))
                                    (sub (add (var "rIn") (var "amountIn")) (var "fee"))
          ]
      , fun "deposit" [("a", u112), ("b", u112)] [("minted", uint256)] External Nonpayable
          [ var "minted" =: add (conv uint256 (var "a")) (var "b")
          , assignTup [Just "reserveA", Just "reserveB"]
              (tupList [add (st "reserveA") (var "a"), add (st "reserveB") (var "b")])
          , st "totalShares" +=: var "minted"
          , field mine "shares" +=: var "minted"
          , field mine "since" =: conv u32 timestamp
          , st "lastUpdate" =: conv u32 timestamp
          , st "kLast" =: mul (conv uint256 (st "reserveA")) (st "reserveB")
          ]
      , fun "swap" [("amountIn", uint256), ("aToB", boolT)] [("amountOut", uint256)] External Nonpayable
          [ ifThen (gt (var "amountIn") (typeMax u112)) [revertE "TooLarge" [var "amountIn"]]
          , assignTup [Just "amountOut", Nothing] (tupCall (callE "quote" [var "amountIn", var "aToB"]))
          , declTup [Just ("rIn", uint256), Just ("rOut", uint256)] (tupCall (callE "ordered" [var "aToB"]))
          , assignTup [Just "rIn", Just "rOut"]
              (tupList [add (var "rIn") (var "amountIn"), sub (var "rOut") (var "amountOut")])
          , ifThen (gt (var "rIn") (typeMax u112)) [revertE "TooLarge" [var "rIn"]]
          , ifS (var "aToB")
              [assignTup [Just "reserveA", Just "reserveB"] (tupList [conv u112 (var "rIn"), conv u112 (var "rOut")])]
              [assignTup [Just "reserveA", Just "reserveB"] (tupList [conv u112 (var "rOut"), conv u112 (var "rIn")])]
          , st "lastUpdate" =: conv u32 timestamp
          , emit "Swapped" [sender, var "amountIn", var "amountOut", var "aToB"]
          ]
      ]
      Nothing
  , contract "Router"
      [ stateVar Public (named "Pool") "pool" Nothing
      , stateVar Public uint256 "lastOut" Nothing
      , stateVar Public uint256 "lastFee" Nothing
      ]
      [ fun "preview" [("amountIn", uint256), ("aToB", boolT)] [("", uint256)] External Nonpayable
          [ assignTup [Just "lastOut", Just "lastFee"]
              (tupCall (extCall (st "pool") "quote" [var "amountIn", var "aToB"]))
          , ret (st "lastOut")
          ]
      , fun "reservesSum" [] [("total", uint256)] External View
          [ declTup [Just ("a", u112), Just ("b", u112), Nothing] (tupCall (extCall (st "pool") "getReserves" []))
          , var "total" =: add (conv uint256 (var "a")) (var "b")
          ]
      , fun "sharesOf" [("who", addressT)] [("", uint256)] External View
          [ declTup [Just ("s", uint256), Nothing] (tupCall (extCall (st "pool") "positions" [var "who"]))
          , ret (var "s")
          ]
      ]
      (Just (ctor [("p", named "Pool")] [st "pool" =: var "p"]))
  , contract "PoolTest"
      [stateVar Public (named "Pool") "pool" Nothing]
      [ fun "invariant_kNeverDecreases" [] [("", boolT)] External View
          [ declTup [Just ("a", u112), Just ("b", u112), Nothing] (tupCall (extCall (st "pool") "getReserves" []))
          , ret (ge (mul (conv uint256 (var "a")) (var "b")) (extCall (st "pool") "kLast" []))
          ]
      ]
      (Just (ctor [("p", named "Pool")] [st "pool" =: var "p"]))
  ]
  where
    u112 = uintN 112
    u32 = uintN 32
    mine = st "positions" ! sender

-- | @examples/Market.sol@ (F13c, ADR 0033): a struct, o enum, o evento e o
-- erro são de nível de arquivo, e a interface usa a struct nas assinaturas.
marketSource :: Sprogram
marketSource =
  fileProgram
  [struct "Offer" [("maker", addressT), ("side", named "Side"), ("amount", u64), ("price", u64)]]
  [enum "Side" ["Buy", "Sell"]]
  [event "Posted" [(uint256, True), (addressT, True), (named "Side", False), (u64, False)]]
  [customError "NotMaker" [uint256, addressT]]
  [ interface "IBook"
      [ extFun "post" [("o", memory offer)] [("id", uint256)] Nonpayable
      , extFun "offerOf" [("id", uint256)] [("o", memory offer)] View
      , extFun "cancel" [("id", uint256)] [] Nonpayable ]
  , contract "Book"
      [ stateVar Public (mapping uint256 offer) "offers" Nothing
      , stateVar Public uint256 "count" Nothing
      , stateVar Public uint256 "openBuy" Nothing
      , stateVar Public uint256 "openSell" Nothing
      , stateVar Public uint256 "posted" Nothing
      , stateVar Public uint256 "cancelled" Nothing
      ]
      [ fun "post" [("o", memory offer)] [("id", uint256)] External Nonpayable
          [ ifThen (ne (field (var "o") "maker") sender) [revertE "NotMaker" [st "count", sender]]
          , requireMsg (gt (field (var "o") "amount") (lit 0)) "empty offer"
          , var "id" =: st "count"
          , st "offers" ! var "id" =: var "o"
          , st "count" +=: lit 1
          , st "posted" +=: field (var "o") "amount"
          , ifS (eq (field (var "o") "side") (enumVal "Side" "Buy"))
              [st "openBuy" +=: field (var "o") "amount"]
              [st "openSell" +=: field (var "o") "amount"]
          , emit "Posted" [var "id", sender, field (var "o") "side", field (var "o") "amount"]
          ]
      , fun "offerOf" [("id", uint256)] [("o", memory offer)] External View
          [var "o" =: st "offers" ! var "id"]
      , fun "cancel" [("id", uint256)] [] External Nonpayable
          [ decl offer "o" (st "offers" ! var "id")
          , ifThen (ne (field (var "o") "maker") sender) [revertE "NotMaker" [var "id", sender]]
          , ifS (eq (field (var "o") "side") (enumVal "Side" "Buy"))
              [st "openBuy" -=: field (var "o") "amount"]
              [st "openSell" -=: field (var "o") "amount"]
          , st "cancelled" +=: field (var "o") "amount"
          , delete (st "offers" ! var "id")
          ]
      ]
      Nothing
  , contract "Trader"
      [ stateVar Public (named "IBook") "book" Nothing
      , stateVar Public uint256 "lastId" Nothing
      ]
      [ fun "buy" [("amount", u64), ("price", u64)] [("id", uint256)] External Nonpayable
          [ var "id" =: extCall (st "book") "post"
              [structE "Offer" [self, enumVal "Side" "Buy", var "amount", var "price"]]
          , st "lastId" =: var "id" ]
      , fun "sell" [("amount", u64), ("price", u64)] [("id", uint256)] External Nonpayable
          [ var "id" =: extCall (st "book") "post"
              [structE "Offer" [self, enumVal "Side" "Sell", var "amount", var "price"]]
          , st "lastId" =: var "id" ]
      , fun "cancelLast" [] [] External Nonpayable [extS (st "book") "cancel" [st "lastId"]]
      , fun "sideOf" [("id", uint256)] [("s", named "Side")] External View
          [ decl (memory offer) "o" (extCall (st "book") "offerOf" [var "id"])
          , var "s" =: field (var "o") "side" ]
      , fun "value" [("id", uint256)] [("v", uint256)] External View
          [ decl (memory offer) "o" (extCall (st "book") "offerOf" [var "id"])
          , var "v" =: mul (conv uint256 (field (var "o") "amount")) (conv uint256 (field (var "o") "price")) ]
      ]
      (Just (ctor [("b", named "IBook")] [st "book" =: var "b"]))
  , contract "BookTest"
      [stateVar Public (named "Book") "book" Nothing]
      [ fun "invariant_conservation" [] [("r", boolT)] External View
          [ ret (eq (add (add (extCall (st "book") "openBuy" []) (extCall (st "book") "openSell" []))
                         (extCall (st "book") "cancelled" []))
                    (extCall (st "book") "posted" [])) ]
      ]
      (Just (ctor [("b", named "Book")] [st "book" =: var "b"]))
  ]
  where
    u64 = uintN 64
    offer = named "Offer"

-- | @examples/Ring.sol@ (F13d, ADR 0034): tamanhos de array dados por
-- constantes, @tag.length@ de um @bytes4@ e o resultado de uma chamada de
-- baixo nível numa variável de estado.
ringSource :: Sprogram
ringSource =
  programOf
  [ withEvents [] [customError "Empty" []]
    $ contractT "Ring"
      [struct "Window" [("values", arrayLen u64 (LName "SIZE")), ("count", uint8)]] []
      [ constant Internal uint256 "SIZE" (lit 4)
      , constant Internal uint256 "HISTORY" (mul (var "SIZE") (lit 2))
      , stateVar Internal (named "Window") "window" Nothing
      , stateVar Public (arrayLen u64 (LName "HISTORY")) "history" Nothing
      , stateVar Public uint256 "pushes" Nothing
      , stateVar Public addressT "watcher" Nothing
      , stateVar Public boolT "notified" Nothing
      , stateVar Public (bytesN 4) "tag" (Just (hex 8 0x52494e47))
      ]
      [ fun "push" [("v", u64)] [] External Nonpayable
          [ values ! modE (st "pushes") (var "SIZE") =: var "v"
          , st "history" ! modE (st "pushes") (var "HISTORY") =: var "v"
          , ifThen (lt (conv uint256 count) (var "SIZE")) [count +=: lit 1]
          , st "pushes" +=: lit 1
          , lowCall (LtSet "notified") (st "watcher") Nothing
          ]
      , fun "count" [] [("c", uint8)] External View [var "c" =: count]
      , fun "sum" [] [("s", uint256)] Public View
          [ decl uint256 "i" (lit 0)
          , while (lt (var "i") (conv uint256 count))
              [var "s" +=: values ! var "i", var "i" +=: lit 1]
          ]
      , fun "average" [] [("a", uint256)] External View
          [ ifThen (eq count (lit 0)) [revertE "Empty" []]
          , var "a" =: divE (callE "sum" []) (conv uint256 count)
          ]
      , fun "snapshot" [] [("s", memory (arrayLen u64 (LName "SIZE")))] External View
          [var "s" =: values]
      , fun "tagWidth" [] [("w", uint8)] External View [var "w" =: lengthE (st "tag")]
      ]
      (Just (ctor [("w", addressT)] [st "watcher" =: var "w"]))
  , withFallback False [st "pings" +=: lit 1]
      (contract "Watcher" [stateVar Public uint256 "pings" Nothing] [] Nothing)
  , contract "RingTest"
      [stateVar Public (named "Ring") "ring" Nothing]
      [ fun "invariant_countFollowsPushes" [] [("r", boolT)] External View
          [ decl uint256 "p" (extCall (st "ring") "pushes" [])
          , decl uint256 "c" (conv uint256 (extCall (st "ring") "count" []))
          , ret (eq (var "c") (cond (lt (var "p") (lit 4)) (var "p") (lit 4)))
          ]
      ]
      (Just (ctor [("r", named "Ring")] [st "ring" =: var "r"]))
  ]
  where
    u64 = uintN 64
    count = field (st "window") "count"
    values = field (st "window") "values"
