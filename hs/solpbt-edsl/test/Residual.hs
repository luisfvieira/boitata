-- | O que a EDSL confere na montagem (os erros residuais do ADR 0020), e as
-- escolhas da tradução que evitam erros da elaboração: nomes de locais novos,
-- literais com o tipo explícito e divisões feitas na execução.
module Residual (residualTests) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)
import qualified Prelude as P

import Data.List (isInfixOf)
import SolPbt.Core.World (Outcome (..), Revert (..), deploy, int, renderOutcome, uint)
import qualified SolPbt.Core.World as W
import SolPbt.EDSL
import Test.Tasty
import Test.Tasty.HUnit

data T
data U
data Node
data Weird = Fine | Odd'
  deriving (Show, Enum, Bounded)

instance SolEnum Weird

instance SolStruct Node where
  type Fields Node = '[ "value" ::: UInt256, "children" ::: DArray (Struct Node) ]

-- | A montagem falha com uma mensagem que contém @expected@.
residual :: String -> String -> [AnyContract] -> TestTree
residual name expected cs = testCase name $ case program cs of
  Left err -> assertBool ("mensagem inesperada: " <> err) (expected `isInfixOf` err)
  Right p -> assertFailure ("o programa foi montado: " <> show p)

one :: ContractDef T a -> [AnyContract]
one c = [anyContract c]

alice :: W.Address
alice = 0xA11CE

-- | Implanta @T@ e chama @f@ sem argumentos.
runF :: [AnyContract] -> Either String Outcome
runF cs = do
  w <- newWorldEdsl cs
  case deploy alice "T" [] w of
    (Success [], a, w') -> Right (fst (W.call alice a "f" [] w'))
    (o, _, _) -> Left (renderOutcome o)

residualTests :: TestTree
residualTests = testGroup "montagem"
  [ testGroup "erros residuais"
      [ residual "membros com o mesmo nome" "nome repetido: x" $ one $ contract $ do
          _ <- stateVar @UInt256 public "x"
          _ <- fn public pureFn "x" () () $ \() () -> pure ()
          pure ()
      , residual "membro com o nome de um contrato" "nome repetido: U" $
          [ anyContract (contract @T (stateVar @UInt256 public "U"))
          , anyContract (contract @U (pure ())) ]
      , residual "nome de membro inválido" "nome inválido: delete" $ one $ contract $
          stateVar @UInt256 public "delete"
      , residual "dois contratos com o mesmo nome" "dois contratos com o nome T" $
          let c = contract @T (pure ()) in [anyContract c, anyContract c]
      , residual "literal fora da faixa" "não cabe em uint8" $ one $ contract $
          fn public pureFn "f" () (arg @UInt8 "r") $ \() _ -> ret 300
      , residual "literal negativo sem sinal" "não cabe em uint8" $ one $ contract $
          fn public pureFn "f" () (arg @UInt8 "r") $ \() _ -> ret (-1)
      , residual "índice literal fora de um array fixo" "fora de um array de 3" $ one $ contract $ do
          a <- stateVar @(Array UInt8 3) public "a"
          fn public view "f" () (arg "r") $ \() _ -> ret (a ! 3)
      , residual "índice literal fora de um bytesN" "fora de um bytes2" $ one $ contract $
          fn public pureFn "f" (arg @Bytes2 "x") (arg "r") $ \x _ -> ret (x ! 2)
      , residual "struct recursiva" "a struct Node é recursiva" $ one $ contract $
          stateVar @(Struct Node) internal "n"
      , residual "enum com membro inválido" "membro inválido Odd'" $ one $ contract $
          stateVar @(EnumOf Weird) public "w"
      , residual "contrato fora do programa" "o contrato U" $ one $ contract $
          stateVar @(Contract U) public "u"
      , residual "dois construtores" "mais de um constructor" $ one $ contract $ do
          ctor () $ \() -> pure ()
          ctor () $ \() -> pure ()
      , residual "cláusula catch repetida" "mais de uma cláusula catch Error" $ one $ contract $ mdo
          g <- fn public view "g" () () $ \() () -> pure ()
          fn public nonpayable "f" () () $ \() () ->
            try_ this g () (\() -> pure ()) (catchError (pure ()) <> catchError (pure ()))
      ]
  , testGroup "tradução"
      [ testCase "nomes de locais novos e fora das palavras reservadas" $ do
          let c = contract @T $ do
                x <- stateVar @UInt256 public "x"
                fn public nonpayable "f" (arg "x", arg "x", arg "delete") (arg "f") $ \(a, b, d) r -> do
                  y <- local "x" (a + b + d)
                  x .= y
                  r .= x
          either assertFailure (const (pure ())) (elaborateProgram [anyContract c])
      , testCase "literais tipados não são dobrados: a soma transborda na execução" $
          runF [anyContract (contract @T (fn public pureFn "f" () (arg @UInt8 "r") $ \() _ ->
                                            ret (lit (UInt 200) + 100)))]
            @?= Right (Reverted (RevertPanic 0x11))
      , testCase "divisão entre constantes é feita na execução" $
          runF [anyContract (contract @T $ do
                  c <- constant @UInt16 internal "C" 10000
                  z <- constant @UInt16 internal "Z" 0
                  q <- constant @UInt16 internal "Q" (c / 20)
                  fn public pureFn "f" () (arg @UInt16 "r") $ \() _ -> do
                    require (q == 500) "q"
                    ret (c / z))]
            @?= Right (Reverted (RevertPanic 0x12))
      , testCase "literais negativos e bytes" $
          runF [anyContract (contract @T (fn public pureFn "f" () (arg @Int8 "r") $ \() _ -> do
                  require ((lit (BytesN 0x1234) :: Exp T ConstE 'R Bytes2) .&. 0x00ff == 0x0034) "bytes"
                  ret (i8 (-5) + (-3))))]
            @?= Right (Success [int (-8)])
      , testCase "constante e expoente: 2 ** 40" $
          runF [anyContract (contract @T $ do
                  cap <- constant @UInt64 internal "CAP" (2 ** u8 40)
                  fn public pureFn "f" () (arg @UInt64 "r") $ \() _ -> ret (shr cap (u8 30)))]
            @?= Right (Success [uint (2 P.^ (10 :: Int))])
      ]
  ]
