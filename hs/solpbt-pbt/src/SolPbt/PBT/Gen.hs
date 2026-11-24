-- | Geradores de chamadas, dirigidos pela assinatura das entradas, com viés
-- para valores de borda.
module SolPbt.PBT.Gen
  ( GenEnv (..)
  , remember
  , genCall
  , genValue
  , genUint
  , genAddress
  , uintEdges
  ) where

import Data.List (nub)
import SolPbt.Core.World
import SolPbt.PBT.Call
import Test.QuickCheck (Gen, arbitrary, choose, elements, frequency)

-- | O que os geradores sabem do mundo.
data GenEnv = GenEnv
  { envActors :: [Address]     -- ^ remetentes e destinatários preferidos (não vazio)
  , envTargets :: [Address]    -- ^ contratos implantados
  , envUints :: [Integer]      -- ^ dicionário: inteiros vistos no estado e nas chamadas
  }

-- | Acrescenta ao dicionário os inteiros usados numa chamada.
remember :: Call -> GenEnv -> GenEnv
remember c env = env {envUints = take dictionarySize (nub (new <> envUints env))}
  where
    new = [z | (TUint _, VInt z) <- zip (entryParams (entrySig (callEntry c))) (callArgs c)]

dictionarySize :: Int
dictionarySize = 32

genCall :: GenEnv -> [Entry] -> Gen Call
genCall env entries = do
  e <- elements entries
  from <- elements (envActors env)
  args <- traverse (genValue env) (entryParams (entrySig e))
  pure (Call from e args)

-- | Um valor do tipo dado. Parâmetros de funções externas nunca são
-- mapeamentos (o type checker rejeita); para eles, devolve o padrão.
genValue :: GenEnv -> Ty -> Gen Value
genValue _ TBool = VBool <$> arbitrary
genValue env (TUint n) = VInt <$> genUint (envUints env) n
genValue env TAddress = VInt <$> genAddress env
genValue _ (TMapping _ _) = pure (VInt 0)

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
