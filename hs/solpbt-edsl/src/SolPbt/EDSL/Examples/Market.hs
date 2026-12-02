{-# LANGUAGE OverloadedRecordDot #-}

-- | @examples/Market.sol@ na EDSL (F13c, ADR 0033): a struct e o enum de
-- nível de arquivo ('StructScope', 'EnumScope'), o evento e o erro de nível
-- de arquivo ('fileEvent', 'fileError') e uma interface cujas assinaturas
-- usam a struct.
module SolPbt.EDSL.Examples.Market
  ( Book
  , Trader
  , BookTest
  , IBook
  , Offer
  , Side (..)
  , IBookH (..)
  , BookH (..)
  , iBook
  , book
  , trader
  , bookTest
  , marketProgram
  ) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import SolPbt.EDSL

data Book
data Trader
data BookTest
data IBook
data Offer

data Side = Buy | Sell
  deriving (Eq, Show, Enum, Bounded)

instance SolEnum Side where
  type EnumScope Side = 'FileScope

instance SolStruct Offer where
  type Fields Offer =
    '[ "maker" ::: Address, "side" ::: EnumOf Side, "amount" ::: UInt 64, "price" ::: UInt 64 ]
  type StructScope Offer = 'FileScope

posted :: Event ctr '[Indexed UInt256, Indexed Address, EnumOf Side, UInt 64]
posted = fileEvent "Posted"

notMaker :: ErrorH ctr '[UInt256, Address]
notMaker = fileError "NotMaker"

-- | As funções da interface @IBook@.
data IBookH = IBookH
  { hPost :: Fn IBook '[Mem (Struct Offer)] '[UInt256] 'VExternal 'MNonpayable
  , hOfferOf :: Fn IBook '[UInt256] '[Mem (Struct Offer)] 'VExternal 'MView
  , hCancel :: Fn IBook '[UInt256] '[] 'VExternal 'MNonpayable
  }

iBook :: ContractDef IBook IBookH
iBook = interface $ do
  p <- ifaceFn nonpayable "post" (arg @(Mem (Struct Offer)) "o") (arg @UInt256 "id")
  o <- ifaceFn view "offerOf" (arg @UInt256 "id") (arg @(Mem (Struct Offer)) "o")
  c <- ifaceFn nonpayable "cancel" (arg @UInt256 "id") ()
  pure (IBookH p o c)

-- | Os getters do livro que o contrato de teste lê.
data BookH = BookH
  { hOpenBuy :: Fn Book '[] '[UInt256] 'VExternal 'MView
  , hOpenSell :: Fn Book '[] '[UInt256] 'VExternal 'MView
  , hPosted :: Fn Book '[] '[UInt256] 'VExternal 'MView
  , hCancelled :: Fn Book '[] '[UInt256] 'VExternal 'MView
  }

book :: ContractDef Book BookH
book = contract $ do
  offers <- stateVar @(Mapping UInt256 (Struct Offer)) public "offers"
  count <- stateVar @UInt256 public "count"
  (openBuy, openBuyG) <- publicVar @UInt256 "openBuy"
  (openSell, openSellG) <- publicVar @UInt256 "openSell"
  (postedV, postedG) <- publicVar @UInt256 "posted"
  (cancelled, cancelledG) <- publicVar @UInt256 "cancelled"
  _ <- fn external nonpayable "post" (arg @(Mem (Struct Offer)) "o") (arg @UInt256 "id") $ \o i -> do
    ifThen (o.maker /= sender) $ revertWith notMaker (count, sender)
    require (o.amount > 0) "empty offer"
    i .= count
    offers ! i .= o
    count += 1
    postedV += conv o.amount
    ifElse (o.side == lit (EnumOf Buy))
      (openBuy += conv o.amount)
      (openSell += conv o.amount)
    emit posted (i, sender, o.side, o.amount)
  _ <- fn external view "offerOf" (arg @UInt256 "id") (arg @(Mem (Struct Offer)) "o") $ \i o ->
    o .= copy (offers ! i)
  _ <- fn external nonpayable "cancel" (arg @UInt256 "id") () $ \i () -> do
    o <- local "o" (offers ! i)
    ifThen (o.maker /= sender) $ revertWith notMaker (i, sender)
    ifElse (o.side == lit (EnumOf Buy))
      (openBuy -= conv o.amount)
      (openSell -= conv o.amount)
    cancelled += conv o.amount
    delete (offers ! i)
  pure (BookH openBuyG openSellG postedG cancelledG)

trader :: ContractDef Trader ()
trader = contract $ do
  let IBookH post offerOf cancel = handles iBook
  target <- stateVar @(Contract IBook) public "book"
  lastId <- stateVar @UInt256 public "lastId"
  _ <- fn external nonpayable "buy" (arg @(UInt 64) "amount", arg @(UInt 64) "price") (arg @UInt256 "id") $
    \(amount, price) i -> do
      r <- extAs "r" target post (struct @Offer (self, lit (EnumOf Buy), amount, price))
      i .= r
      lastId .= r
  _ <- fn external nonpayable "sell" (arg @(UInt 64) "amount", arg @(UInt 64) "price") (arg @UInt256 "id") $
    \(amount, price) i -> do
      r <- extAs "r" target post (struct @Offer (self, lit (EnumOf Sell), amount, price))
      i .= r
      lastId .= r
  _ <- fn external nonpayable "cancelLast" () () $ \() () -> ext_ target cancel lastId
  _ <- fn external view "sideOf" (arg @UInt256 "id") (arg @(EnumOf Side) "s") $ \i s -> do
    o <- extAs "o" target offerOf i
    s .= o.side
  _ <- fn external view "value" (arg @UInt256 "id") (arg @UInt256 "v") $ \i v -> do
    o <- extAs "o" target offerOf i
    v .= conv @UInt256 o.amount * conv o.price
  ctor (arg "b") $ \b -> target .= b

bookTest :: ContractDef BookTest ()
bookTest = contract $ do
  let BookH openBuyG openSellG postedG cancelledG = handles book
  target <- stateVar @(Contract Book) public "book"
  _ <- fn external view "invariant_conservation" () (arg @Bool "r") $ \() _ ->
    ret (ext target openBuyG () + ext target openSellG () + ext target cancelledG () == ext target postedG ())
  ctor (arg "b") $ \b -> target .= b

marketProgram :: [AnyContract]
marketProgram = [anyContract iBook, anyContract book, anyContract trader, anyContract bookTest]
