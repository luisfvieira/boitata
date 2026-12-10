-- | Shrinking de sequências de passos.
--
-- Os candidatos vêm em ordem do mais agressivo para o mais fino: remover
-- blocos de passos (do maior para o menor), trocar um remetente por um ator
-- anterior em todos os seus passos, depois trocar o remetente de um passo por um
-- ator anterior e reduzir argumentos, valores e avanços do bloco. Cada
-- candidato é estritamente menor numa ordem bem fundada (tamanho da
-- sequência; posição do ator; valor dos inteiros), então 'minimize' sempre
-- termina.
module SolPbt.PBT.Shrink
  ( minimize
  , shrinkSequence
  , shrinkStep
  , shrinkCall
  , shrinkValue
  , sequenceCost
  ) where

import Data.List (nub)
import SolPbt.Core.World
import SolPbt.PBT.Call
import Test.QuickCheck (shrinkIntegral)

-- | Reduz uma sequência que falha. @test@ reexecuta um candidato e, se ele
-- ainda falha do mesmo jeito, devolve o prefixo até a falha. A busca é
-- gulosa: aceita o primeiro candidato que falha e recomeça dele, até nenhum
-- falhar ou acabar o orçamento de execuções. Devolve a sequência final e o
-- número de reduções aceitas.
minimize :: [Address] -> Int -> ([Step] -> Maybe [Step]) -> [Step] -> ([Step], Int)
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

shrinkSequence :: [Address] -> [Step] -> [[Step]]
shrinkSequence actors xs = removals <> renames <> perStep
  where
    len = length xs
    sizes = takeWhile (>= 1) (iterate (`div` 2) len)
    removals = [take i xs <> drop (i + k) xs | k <- sizes, i <- [0, k .. len - k]]
    -- Um remetente de dois ou mais passos trocado por um ator anterior em
    -- todos eles de uma vez: quando os passos dependem de terem o mesmo
    -- remetente (o dono de uma entrada a atualiza), trocar um de cada vez
    -- não mantém a falha.
    senders = [s | Just s <- map stepSender xs]
    renames =
      [ map (renameSender x y) xs
      | x <- nub senders, length (filter (== x) senders) >= 2, y <- earlierActors actors x ]
    perStep =
      [take i xs <> [c'] <> drop (i + 1) xs | (i, c) <- zip [0 ..] xs, c' <- shrinkStep actors c]

stepSender :: Step -> Maybe Address
stepSender (StepCall c) = Just (callSender c)
stepSender (StepSend from _ _) = Just from
stepSender _ = Nothing

renameSender :: Address -> Address -> Step -> Step
renameSender x y (StepCall c) | callSender c == x = StepCall c {callSender = y}
renameSender x y (StepSend from t v) | from == x = StepSend y t v
renameSender _ _ s = s

shrinkStep :: [Address] -> Step -> [Step]
shrinkStep actors (StepCall c) = map StepCall (shrinkCall actors c)
shrinkStep actors (StepSend from t v) =
  [StepSend a t v | a <- earlierActors actors from] <> [StepSend from t v' | v' <- shrinkIntegral v]
shrinkStep _ (StepWarp d) = [StepWarp d' | d' <- shrinkIntegral d, d' >= 1]
shrinkStep _ (StepRoll d) = [StepRoll d' | d' <- shrinkIntegral d, d' >= 1]
shrinkStep _ (StepRandao r) = map StepRandao (shrinkIntegral r)

-- | Remetente trocado por um ator anterior; depois cada argumento reduzido.
shrinkCall :: [Address] -> Call -> [Call]
shrinkCall actors c@(Call from e args wei) =
  [c {callSender = a} | a <- earlierActors actors from]
  <> [c {callValue = w} | w <- shrinkIntegral wei]
  <> [ c {callArgs = take i args <> [v'] <> drop (i + 1) args}
     | (i, (t, v)) <- zip [0 ..] (zip (entryParams (entrySig e)) args)
     , v' <- shrinkValue actors t v ]

-- | Inteiros e @bytesM@ em direção a zero; endereços em direção aos primeiros atores
-- (um endereço que não é ator pode virar qualquer ator); @true@ vira @false@.
-- Arrays dinâmicos perdem elementos (primeiro todos, depois um de cada vez);
-- depois, em arrays e structs, cada componente é reduzido.
shrinkValue :: [Address] -> Ty -> Dval -> [Dval]
shrinkValue actors (TMem t) d = shrinkValue actors t d
shrinkValue _ (TUint _) (DVal (VInt z)) = map (DVal . VInt) (shrinkIntegral z)
shrinkValue _ (TInt _) (DVal (VInt z)) = map (DVal . VInt) (shrinkIntegral z)
shrinkValue _ (TBytes _) (DVal (VInt z)) = map (DVal . VInt) (shrinkIntegral z)
shrinkValue _ (TEnum _ _) (DVal (VInt z)) = map (DVal . VInt) (shrinkIntegral z)
shrinkValue actors TAddress (DVal (VInt a)) = map (DVal . VInt) (earlierActors actors a)
shrinkValue actors TAddrPay d = shrinkValue actors TAddress d
shrinkValue actors (TContract _) d = shrinkValue actors TAddress d
shrinkValue _ TBool (DVal (VBool True)) = [DVal (VBool False)]
shrinkValue _ TString (DVal (VStr x)) = map (DVal . VStr) (shrinkString x)
shrinkValue actors (TDArray et) (DArr ds) =
  [DArr [] | length ds > 1]
  <> [DArr (take i ds <> drop (i + 1) ds) | i <- [0 .. length ds - 1]]
  <> map DArr (pointwise actors (repeat et) ds)
shrinkValue actors (TArray et _) (DArr ds) = map DArr (pointwise actors (repeat et) ds)
shrinkValue actors (TStruct _ fs) (DTup ds) = map DTup (pointwise actors fs ds)
shrinkValue _ _ _ = []

-- | Uma string: a vazia, metade, um byte a menos (cada posição) e cada byte
-- trocado por @a@.
shrinkString :: String -> [String]
shrinkString [] = []
shrinkString x =
  nub $ [""] <> [take (length x `div` 2) x | length x > 2]
    <> [take i x <> drop (i + 1) x | i <- [0 .. length x - 1]]
    <> [take i x <> "a" <> drop (i + 1) x | (i, ch) <- zip [0 ..] x, ch /= 'a']

-- | Cada componente reduzido, um de cada vez.
pointwise :: [Address] -> [Ty] -> [Dval] -> [[Dval]]
pointwise actors ts ds =
  [take i ds <> [d'] <> drop (i + 1) ds | (i, (t, d)) <- zip [0 ..] (zip ts ds), d' <- shrinkValue actors t d]

-- | Ordem usada para escolher entre contraexemplos já reduzidos: primeiro o
-- número de passos, depois o tamanho dos remetentes, argumentos, valores e
-- avanços do bloco (posição do ator; valor dos inteiros).
sequenceCost :: [Address] -> [Step] -> (Int, Integer)
sequenceCost actors xs = (length xs, sum (map stepCost xs))
  where
    rank a = toInteger (length (earlierActors actors a))
    stepCost (StepCall (Call from e args v)) =
      rank from + v + sum (zipWith argCost (entryParams (entrySig e)) args)
    stepCost (StepSend from _ v) = rank from + v
    stepCost (StepWarp d) = d
    stepCost (StepRoll d) = d
    stepCost (StepRandao r) = r
    argCost (TMem t) d = argCost t d
    argCost TAddress (DVal (VInt a)) = rank a
    argCost TAddrPay (DVal (VInt a)) = rank a
    argCost (TContract _) (DVal (VInt a)) = rank a
    argCost _ (DVal (VInt z)) = abs z
    argCost _ (DVal (VBool b)) = if b then 1 else 0
    argCost (TStruct _ fs) (DTup ds) = sum (zipWith argCost fs ds)
    argCost (TArray et _) (DArr ds) = sum (map (argCost et) ds)
    argCost (TDArray et) (DArr ds) = toInteger (length ds) + sum (map (argCost et) ds)
    argCost _ _ = 0

earlierActors :: [Address] -> Address -> [Address]
earlierActors actors a = takeWhile (/= a) actors
