-- | Geradores de passos, dirigidos pela assinatura das entradas, com viés
-- para valores de borda.
module SolPbt.PBT.Gen
  ( GenEnv (..)
  , remember
  , genStep
  , genCall
  , genValue
  , genUint
  , genInt
  , genAddress
  , genWei
  , genWarp
  , genRoll
  , uintEdges
  , intEdges
  ) where

import Data.List (nub)
import SolPbt.Core.World
import SolPbt.PBT.Call
import Test.QuickCheck (Gen, arbitrary, choose, elements, frequency, vectorOf)

-- | O que os geradores sabem do mundo e da campanha.
data GenEnv = GenEnv
  { envActors :: [Address]     -- ^ remetentes e destinatários preferidos (não vazio)
  , envTargets :: [Address]    -- ^ contratos implantados
  , envUints :: [Integer]      -- ^ dicionário: inteiros vistos no estado e nas chamadas
  , envSends :: [SendTarget]   -- ^ contratos com @receive@ ou @fallback@
  , envBlockSteps :: Bool      -- ^ gerar mudanças do bloco
  , envWeiCap :: Integer       -- ^ o maior saldo de um ator no mundo inicial
  }

-- | Acrescenta ao dicionário os inteiros usados num passo.
remember :: Step -> GenEnv -> GenEnv
remember s env = env {envUints = take dictionarySize (nub (new <> envUints env))}
  where
    new = case s of
      StepCall c -> concat (zipWith scalars (entryParams (entrySig (callEntry c))) (callArgs c))
      _ -> []
    scalars t d = case (t, d) of
      (TMem t', _) -> scalars t' d
      (TStruct _ fs, DTup ds) -> concat (zipWith scalars fs ds)
      (TArray et _, DArr ds) -> concatMap (scalars et) ds
      (TDArray et, DArr ds) -> concatMap (scalars et) ds
      (_, DVal (VInt z)) | numeric t -> [z]
      _ -> []
    numeric t = case t of
      TUint _ -> True
      TInt _ -> True
      TBytes _ -> True
      TEnum _ _ -> True
      _ -> False

dictionarySize :: Int
dictionarySize = 32

-- | Um passo: quase sempre uma chamada; às vezes um envio de ether a um
-- contrato com @receive@/@fallback@ ou uma mudança do bloco.
genStep :: GenEnv -> [Entry] -> Gen Step
genStep env entries = frequency $
  [(16, StepCall <$> genCall env entries)]
  <> [(2, genSend) | not (null (envSends env))]
  <> (if envBlockSteps env
        then [ (2, StepWarp <$> genWarp (envUints env))
             , (1, StepRoll <$> genRoll (envUints env))
             , (1, StepRandao <$> genUint (envUints env) 256) ]
        else [])
  where
    genSend = do
      t <- elements (envSends env)
      from <- elements (envActors env)
      v <- if sendPayable t then genWei env else pure 0
      pure (StepSend from t v)

genCall :: GenEnv -> [Entry] -> Gen Call
genCall env entries = do
  e <- elements entries
  from <- elements (envActors env)
  args <- traverse (genValue env) (entryParams (entrySig e))
  v <- if entryMutability (entrySig e) == Payable then genWei env else pure 0
  pure (Call from e args v)

-- | Valor enviado a uma função @payable@ ou num envio: às vezes zero, quase
-- sempre pequeno, às vezes uniforme até o maior saldo de um ator, às vezes um
-- inteiro de 64 bits com viés de borda, que pode passar do saldo e tornar a
-- transação inválida.
genWei :: GenEnv -> Gen Integer
genWei env = frequency $
  [(1, pure 0), (4, choose (1, 1000)), (1, genUint (envUints env) 64)]
  <> [(2, choose (1, envWeiCap env)) | envWeiCap env > 1000]

-- | Avanço do relógio: poucos segundos, as durações comuns (hora, dia,
-- semana, 30 e 365 dias) com os vizinhos, os inteiros do dicionário que
-- cabem em 40 bits (prazos e atrasos do estado) com os vizinhos, ou um valor
-- qualquer até 2^32.
genWarp :: [Integer] -> Gen Integer
genWarp dict = frequency $
  [ (3, choose (1, 100))
  , (3, elements [d + k | d <- durations, k <- [-1, 0, 1]])
  , (1, choose (1, 2 ^ (32 :: Int)))
  ]
  <> [(3, elements near) | not (null near)]
  where
    durations = [3600, 86400, 7 * 86400, 30 * 86400, 365 * 86400]
    near = nub [v | d <- dict, v <- [d - 1, d, d + 1], v >= 1, v < 2 ^ (40 :: Int)]

-- | Avanço do número do bloco: quase sempre pequeno, às vezes um inteiro do
-- dicionário (com os vizinhos).
genRoll :: [Integer] -> Gen Integer
genRoll dict = frequency $
  [(4, choose (1, 10)), (1, choose (11, 100000))]
  <> [(2, elements near) | not (null near)]
  where
    near = nub [v | d <- dict, v <- [d - 1, d, d + 1], v >= 1, v < 2 ^ (40 :: Int)]

-- | Um valor profundo do tipo dado (ADR 0013): structs campo a campo, arrays
-- fixos com o comprimento do tipo e arrays dinâmicos curtos (quase sempre
-- até 4 elementos, às vezes vazios ou com até 10). Parâmetros de funções
-- externas nunca são mapeamentos (o type checker rejeita); para eles, devolve
-- o padrão.
genValue :: GenEnv -> Ty -> Gen Dval
genValue _ TBool = DVal . VBool <$> arbitrary
genValue env (TUint n) = DVal . VInt <$> genUint (envUints env) n
genValue env (TInt n) = DVal . VInt <$> genInt (envUints env) n
genValue env (TBytes m) = DVal . VInt <$> genUint (envUints env) (8 * m)
genValue env TAddress = DVal . VInt <$> genAddress env
genValue env TAddrPay = genValue env TAddress
genValue env (TContract _) = genValue env TAddress
genValue _ (TEnum _ n) =
  DVal . VInt <$> frequency [(1, elements [0, n - 1]), (2, choose (0, n - 1))]
genValue env (TMem t) = genValue env t
genValue env (TStruct _ fs) = DTup <$> traverse (genValue env) fs
genValue env (TArray et n) = DArr <$> vectorOf (fromInteger n) (genValue env et)
genValue env (TDArray et) = do
  k <- frequency [(1, pure 0), (6, choose (1, 4)), (2, choose (5, 10))]
  DArr <$> vectorOf k (genValue env et)
genValue _ (TMapping _ _) = pure (DVal (VInt 0))

-- | Inteiro de @n@ bits: bordas, pequenos, vizinhos do dicionário ou
-- uniformes no intervalo todo.
genUint :: [Integer] -> Integer -> Gen Integer
genUint dict n = frequency $
  [ (3, elements (uintEdges n))
  , (4, choose (0, min top 100))
  , (2, choose (0, top))
  ]
  <> [(3, elements near) | not (null near)]
  where
    top = 2 ^ n - 1
    near = nub [v | d <- dict, v <- [d - 1, d, d + 1], v >= 0, v <= top]

-- | Inteiro de @n@ bits com sinal: bordas, pequenos (perto de zero), vizinhos
-- do dicionário ou uniformes no intervalo todo.
genInt :: [Integer] -> Integer -> Gen Integer
genInt dict n = frequency $
  [ (3, elements (intEdges n))
  , (4, choose (max lo (-100), min hi 100))
  , (2, choose (lo, hi))
  ]
  <> [(3, elements near) | not (null near)]
  where
    lo = -(2 ^ (n - 1))
    hi = 2 ^ (n - 1) - 1
    near = nub [v | d <- dict, v <- [d - 1, d, d + 1, negate d], v >= lo, v <= hi]

-- | Valores de borda de um @intN@.
intEdges :: Integer -> [Integer]
intEdges n = nub [lo, lo + 1, -2, -1, 0, 1, 2, hi - 1, hi]
  where
    lo = -(2 ^ (n - 1))
    hi = 2 ^ (n - 1) - 1

-- | Valores de borda de um @uintN@.
uintEdges :: Integer -> [Integer]
uintEdges n = nub (filter (<= top) [0, 1, 2, half - 1, half, top - 1, top])
  where
    top = 2 ^ n - 1
    half = 2 ^ (n - 1)

-- | Endereço: quase sempre um ator, às vezes um contrato alvo, o endereço
-- zero ou um endereço qualquer.
genAddress :: GenEnv -> Gen Address
genAddress env = frequency $
  [ (6, elements (envActors env))
  , (1, pure 0)
  , (1, choose (1, 2 ^ (160 :: Int) - 1))
  ]
  <> [(2, elements (envTargets env)) | not (null (envTargets env))]
