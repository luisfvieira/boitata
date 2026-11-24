-- | Shrinking de sequências de chamadas.
--
-- Os candidatos vêm em ordem do mais agressivo para o mais fino: remover
-- blocos de chamadas (do maior para o menor), depois trocar o remetente por
-- um ator anterior e reduzir argumentos. Cada candidato é estritamente menor
-- numa ordem bem fundada (tamanho da sequência; posição do ator; valor dos
-- inteiros), então 'minimize' sempre termina.
module SolPbt.PBT.Shrink
  ( minimize
  , shrinkSequence
  , shrinkCall
  , shrinkValue
  , sequenceCost
  ) where

import SolPbt.Core.World
import SolPbt.PBT.Call
import Test.QuickCheck (shrinkIntegral)

-- | Reduz uma sequência que falha. @test@ reexecuta um candidato e, se ele
-- ainda falha do mesmo jeito, devolve o prefixo até a falha. A busca é
-- gulosa: aceita o primeiro candidato que falha e recomeça dele, até nenhum
-- falhar ou acabar o orçamento de execuções. Devolve a sequência final e o
-- número de reduções aceitas.
minimize :: [Address] -> Int -> ([Call] -> Maybe [Call]) -> [Call] -> ([Call], Int)
minimize actors budget test = go budget 0
  where
    go b n xs = case firstFailing b (shrinkSequence actors xs) of
      (Just xs', b') -> go b' (n + 1) xs'
      (Nothing, _) -> (xs, n)
    firstFailing b _ | b <= 0 = (Nothing, 0)
    firstFailing _ [] = (Nothing, 0)
    firstFailing b (c : cs) = case test c of
      Just c' -> (Just c', b - 1)
      Nothing -> firstFailing (b - 1) cs

shrinkSequence :: [Address] -> [Call] -> [[Call]]
shrinkSequence actors xs = removals <> pointwise
  where
    len = length xs
    sizes = takeWhile (>= 1) (iterate (`div` 2) len)
    removals = [take i xs <> drop (i + k) xs | k <- sizes, i <- [0, k .. len - k]]
    pointwise =
      [take i xs <> [c'] <> drop (i + 1) xs | (i, c) <- zip [0 ..] xs, c' <- shrinkCall actors c]

-- | Remetente trocado por um ator anterior; depois cada argumento reduzido.
shrinkCall :: [Address] -> Call -> [Call]
shrinkCall actors c@(Call from e args) =
  [c {callSender = a} | a <- earlierActors actors from]
  <> [ c {callArgs = take i args <> [v'] <> drop (i + 1) args}
     | (i, (t, v)) <- zip [0 ..] (zip (entryParams (entrySig e)) args)
     , v' <- shrinkValue actors t v ]

-- | Inteiros e @bytesM@ em direção a zero; endereços em direção aos primeiros atores
-- (um endereço que não é ator pode virar qualquer ator); @true@ vira @false@.
shrinkValue :: [Address] -> Ty -> Value -> [Value]
shrinkValue _ (TUint _) (VInt z) = map VInt (shrinkIntegral z)
shrinkValue _ (TInt _) (VInt z) = map VInt (shrinkIntegral z)
shrinkValue _ (TBytes _) (VInt z) = map VInt (shrinkIntegral z)
shrinkValue _ (TEnum _ _) (VInt z) = map VInt (shrinkIntegral z)
shrinkValue actors TAddress (VInt a) = map VInt (earlierActors actors a)
shrinkValue _ TBool (VBool True) = [VBool False]
shrinkValue _ _ _ = []

-- | Ordem usada para escolher entre contraexemplos já reduzidos: primeiro o
-- número de chamadas, depois o tamanho dos remetentes e argumentos (posição do
-- ator; valor dos inteiros).
sequenceCost :: [Address] -> [Call] -> (Int, Integer)
sequenceCost actors xs = (length xs, sum (map callCost xs))
  where
    rank a = toInteger (length (earlierActors actors a))
    callCost (Call from e args) =
      rank from + sum (zipWith argCost (entryParams (entrySig e)) args)
    argCost TAddress (VInt a) = rank a
    argCost _ (VInt z) = abs z
    argCost _ (VBool b) = if b then 1 else 0
    argCost _ _ = 0

earlierActors :: [Address] -> Address -> [Address]
earlierActors actors a = takeWhile (/= a) actors
