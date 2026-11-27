-- | @examples/ValueTypes.sol@ na EDSL. As conversões implícitas da versão
-- Solidity (@return x@ com @x : bytes2@ numa função que devolve @bytes4@)
-- são explícitas aqui.
module SolPbt.EDSL.Examples.ValueTypes (ValueTypes, valueTypes) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import SolPbt.EDSL

data ValueTypes

valueTypes :: ContractDef ValueTypes ()
valueTypes = contract $ do
  lastV <- stateVar @Int16 public "last"
  let pureFn1 n ps body = fn public pureFn n ps (arg "r") $ \xs _ -> ret (body xs)
  _ <- pureFn1 "quotient" (arg @Int8 "a", arg "b") $ \(a, b) -> a / b
  _ <- pureFn1 "remainder" (arg @Int8 "a", arg "b") $ \(a, b) -> a % b
  _ <- pureFn1 "negate" (arg @Int8 "a") neg
  _ <- fn public pureFn "negateUnchecked" (arg @Int8 "a") (arg "r") $ \a _ -> unchecked (ret (neg a))
  _ <- pureFn1 "power" (arg @UInt8 "b", arg @UInt8 "e") $ \(b, e) -> b ** e
  _ <- fn public pureFn "powerUnchecked" (arg @Int8 "b", arg @UInt256 "e") (arg "r") $ \(b, e) _ ->
    unchecked (ret (b ** e))
  _ <- pureFn1 "shiftLeft" (arg @Int16 "a", arg @UInt8 "n") $ \(a, n) -> shl a n
  _ <- pureFn1 "shiftRight" (arg @Int16 "a", arg @UInt8 "n") $ \(a, n) -> shr a n
  _ <- pureFn1 "bitAnd" (arg @Int8 "a", arg "b") $ \(a, b) -> a .&. b
  _ <- pureFn1 "bitOr" (arg @Int8 "a", arg "b") $ \(a, b) -> a .|. b
  _ <- pureFn1 "bitXor" (arg @Int8 "a", arg "b") $ \(a, b) -> a .^. b
  _ <- pureFn1 "bitNot" (arg @Int8 "a") bnot
  _ <- pureFn1 "byteAt" (arg @Bytes2 "x", arg "i") $ \(x, i) -> x ! i
  _ <- pureFn1 "widen" (arg @Bytes2 "x") (conv @Bytes4)
  _ <- pureFn1 "narrow" (arg @Bytes2 "x") (conv @Bytes1)
  _ <- pureFn1 "bytesToUint" (arg @Bytes2 "x") (conv @UInt16)
  _ <- pureFn1 "toUint16" (arg @Int16 "a") (conv @UInt16)
  _ <- pureFn1 "toInt8" (arg @Int16 "a") (conv @Int8)
  _ <- pureFn1 "toInt256" (arg @Int16 "a") (conv @Int256)
  _ <- pureFn1 "choose" (arg "c", arg @UInt8 "a", arg "b") $ \(c, a, b) -> cond c a b
  _ <- fn public nonpayable "store" (arg "v") () $ \v () -> lastV .= v - 1
  pure ()
