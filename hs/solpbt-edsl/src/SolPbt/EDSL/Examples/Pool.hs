{-# LANGUAGE OverloadedRecordDot #-}
{-# LANGUAGE RecursiveDo #-}

-- | @examples/Pool.sol@ na EDSL (F13b, ADR 0032): funções com vários
-- retornos ('rets'), desestruturação de chamadas internas e externas
-- ('callTup', 'extTup', 'fromCall', 'fromExt'), de tuplas ('tupleOf') e
-- componentes omitidos ('Skip').
module SolPbt.EDSL.Examples.Pool
  ( Pool
  , Router
  , PoolTest
  , Position
  , PoolH (..)
  , pool
  , router
  , poolTest
  , poolProgram
  ) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import SolPbt.EDSL

data Pool
data Router
data PoolTest
data Position

instance SolStruct Position where
  type Fields Position = '[ "shares" ::: UInt256, "since" ::: UInt 32 ]

-- | As funções de @Pool@ que o @Router@ e o @PoolTest@ chamam.
data PoolH = PoolH
  { hReserves :: Fn Pool '[] '[UInt 112, UInt 112, UInt 32] 'VPublic 'MView
  , hQuote :: Fn Pool '[UInt256, Bool] '[UInt256, UInt256] 'VPublic 'MView
  , hPositions :: Fn Pool '[Address] '[UInt256, UInt 32] 'VExternal 'MView
  , hKLast :: Fn Pool '[] '[UInt256] 'VExternal 'MView
  }

pool :: ContractDef Pool PoolH
pool = contract $ mdo
  swapped <- event @'[Indexed Address, UInt256, UInt256, Bool] "Swapped"
  empty <- customError @'[] "Empty"
  tooLarge <- customError @'[UInt256] "TooLarge"
  reserveA <- stateVar @(UInt 112) public "reserveA"
  reserveB <- stateVar @(UInt 112) public "reserveB"
  lastUpdate <- stateVar @(UInt 32) public "lastUpdate"
  (kLast, kLastG) <- publicVar @UInt256 "kLast"
  totalShares <- stateVar @UInt256 public "totalShares"
  (positions, positionsG) <- publicVar @(Mapping Address (Struct Position)) "positions"
  let mine = positions ! sender
      maxReserve = conv @UInt256 (typeMax @(UInt 112))
  getReserves <- fn public view "getReserves" () (arg @(UInt 112) "a", arg @(UInt 112) "b", arg @(UInt 32) "t") $
    \() _ -> rets (reserveA, reserveB, lastUpdate)
  ordered <- fn internal view "ordered" (arg @Bool "aToB") (arg @UInt256 "rIn", arg @UInt256 "rOut") $
    \aToB (rIn, rOut) -> do
      (a, b, _) <- callTup ["a", "b", "t"] getReserves ()
      assignTup (rIn, rOut) (tupleOf (conv @UInt256 a, conv @UInt256 b))
      ifThen (not aToB) $ assignTup (rIn, rOut) (tupleOf (rOut, rIn))
  quote <- fn public view "quote" (arg @UInt256 "amountIn", arg @Bool "aToB")
             (arg @UInt256 "amountOut", arg @UInt256 "fee") $ \(amountIn, aToB) (amountOut, fee) -> do
    (rIn, rOut) <- callTup ["rIn", "rOut"] ordered aToB
    ifThen (rIn == 0 || rOut == 0) $ revertWith empty ()
    fee .= amountIn * 3 / 1000
    amountOut .= (amountIn - fee) * rOut / (rIn + amountIn - fee)
  _ <- fn external nonpayable "deposit" (arg @(UInt 112) "a", arg @(UInt 112) "b") (arg @UInt256 "minted") $
    \(a, b) minted -> do
      minted .= conv a + conv b
      assignTup (reserveA, reserveB) (tupleOf (reserveA + a, reserveB + b))
      totalShares += minted
      mine.shares += minted
      mine.since .= conv timestamp
      lastUpdate .= conv timestamp
      kLast .= conv reserveA * conv reserveB
  _ <- fn external nonpayable "swap" (arg @UInt256 "amountIn", arg @Bool "aToB") (arg @UInt256 "amountOut") $
    \(amountIn, aToB) amountOut -> do
      ifThen (amountIn > maxReserve) $ revertWith tooLarge amountIn
      assignTup (amountOut, Skip) (fromCall quote (amountIn, aToB))
      (rIn, rOut) <- callTup ["rIn", "rOut"] ordered aToB
      assignTup (rIn, rOut) (tupleOf (rIn + amountIn, rOut - amountOut))
      ifThen (rIn > maxReserve) $ revertWith tooLarge rIn
      ifElse aToB
        (assignTup (reserveA, reserveB) (tupleOf (conv @(UInt 112) rIn, conv @(UInt 112) rOut)))
        (assignTup (reserveA, reserveB) (tupleOf (conv @(UInt 112) rOut, conv @(UInt 112) rIn)))
      lastUpdate .= conv timestamp
      emit swapped (sender, amountIn, amountOut, aToB)
  pure (PoolH getReserves quote positionsG kLastG)

router :: ContractDef Router ()
router = contract $ do
  let PoolH getReserves quote positionsG _ = handles pool
  target <- stateVar @(Contract Pool) public "pool"
  lastOut <- stateVar @UInt256 public "lastOut"
  lastFee <- stateVar @UInt256 public "lastFee"
  _ <- fn external nonpayable "preview" (arg @UInt256 "amountIn", arg @Bool "aToB") (arg @UInt256 "r") $
    \(amountIn, aToB) _ -> do
      assignTup (lastOut, lastFee) (fromExt target quote (amountIn, aToB))
      ret lastOut
  _ <- fn external view "reservesSum" () (arg @UInt256 "total") $ \() total -> do
    (a, b, _) <- extTup ["a", "b", "t"] target getReserves ()
    total .= conv a + conv b
  _ <- fn external view "sharesOf" (arg @Address "who") (arg @UInt256 "r") $ \who _ -> do
    (s, _) <- extTup ["s", "since"] target positionsG who
    ret s
  ctor (arg "p") $ \p -> target .= p

poolTest :: ContractDef PoolTest ()
poolTest = contract $ do
  let PoolH getReserves _ _ kLastG = handles pool
  target <- stateVar @(Contract Pool) public "pool"
  _ <- fn external view "invariant_kNeverDecreases" () (arg @Bool "r") $ \() _ -> do
    (a, b, _) <- extTup ["a", "b", "t"] target getReserves ()
    k <- extAs "k" target kLastG ()
    ret (conv @UInt256 a * conv b >= k)
  ctor (arg "p") $ \p -> target .= p

poolProgram :: [AnyContract]
poolProgram = [anyContract pool, anyContract router, anyContract poolTest]
