{-# LANGUAGE OverloadedStrings #-}

-- | A reescrita de @for@ e @do@-@while@ em @while@ (F7, ADR 0022).
--
-- @tests/semantica/test/LoopsSource.sol@ é lido pelo parser e impresso, com
-- o contrato renomeado para @LoopsWhile@, em
-- @tests/semantica/test/LoopsWhile.sol@ (um golden: com @SOLPBT_ACCEPT=1@, é
-- reescrito). No EVM, @Loops.t.sol@ confere que os dois contratos executam
-- igual, nos dois geradores, e com os valores abaixo; aqui o interpretador
-- extraído executa o programa lido com os mesmos valores.
module Loops (loopTests) where

import Control.Monad (forM_)
import qualified Data.Text as T
import qualified Data.Text.IO as T
import SolPbt.Core.Interp (Scontract (..), Sprogram (..))
import SolPbt.Core.World
import SolPbt.Syntax (loadProgram, parseProgram, renderDiagnostic, renderProgram)
import System.Directory (doesFileExist)
import Test.Tasty
import Test.Tasty.HUnit

sourceFile, rewrittenFile :: FilePath
sourceFile = "../../tests/semantica/test/LoopsSource.sol"
rewrittenFile = "../../tests/semantica/test/LoopsWhile.sol"

-- | Os resultados esperados para @n = 0 .. 12@ (os mesmos de @Loops.t.sol@).
expected :: [(String, Integer -> [Dval], [Integer])]
expected =
  [ ("sumSkip", one, [0, 1, 3, 3, 7, 12, 12, 19, 27, 27, 37, 48, 48])
  , ("evenSquares", \n -> [uint n, uint 30], [0, 0, 0, 2, 2, 6, 6, 6, 6, 6, 6, 6, 6])
  , ("doOdd", one, [1, 1, 1, 4, 4, 9, 9, 16, 16, 25, 25, 36, 36])
  , ("doBreak", one, [1, 1, 3, 3, 7, 12, 12, 12, 12, 12, 12, 12, 12])
  , ("nested", one, [0, 0, 1, 5, 17, 41, 86, 158, 158, 158, 158, 158, 158])
  , ("returnInside", one, [1, 1, 1, 1, 1, 1, 50, 50, 50, 50, 50, 50, 50])
  ]
  where one n = [uint n]

loopTests :: Bool -> TestTree
loopTests accept = testGroup "laços reescritos em while"
  [ testCase "LoopsWhile.sol é a leitura impressa de LoopsSource.sol" $ do
      p <- readSource
      let out = renderProgram (onContracts (map rename) p)
      if accept
        then T.writeFile rewrittenFile out
        else do
          ok <- doesFileExist rewrittenFile
          if not ok then assertFailure (rewrittenFile <> " não existe (rode com SOLPBT_ACCEPT=1)") else do
            golden <- T.readFile rewrittenFile
            assertBool (rewrittenFile <> " difere da leitura impressa (rode com SOLPBT_ACCEPT=1)") (golden == out)
  , testCase "o interpretador executa os laços lidos com os valores do EVM" $ do
      src <- T.readFile sourceFile
      w0 <- either (assertFailure . T.unpack . renderDiagnostic sourceFile) (newW . snd) (loadProgram sourceFile src)
      let (o, addr, w) = deploy alice "Loops" [] w0
      assertBool (renderOutcome o) (isSuccess o)
      forM_ expected $ \(f, args, vs) ->
        forM_ (zip [0 ..] vs) $ \(n, v) ->
          assertEqual (f <> "(" <> show n <> ")") (Success [uint v]) (fst (call alice addr f (args n) w))
      assertEqual "noHeader()" (Success [uint 5]) (fst (call alice addr "noHeader" [] w))
      forM_ [0, 1, 200, 254, 255] $ \s ->
        assertEqual ("checkedPost(" <> show s <> ")") (Reverted (RevertPanic 0x11))
          (fst (call alice addr "checkedPost" [uint s] w))
  ]
  where
    alice = 0xa11ce
    rename (MkSContract _ sts ens vs fs k evs ers ms i r fb) = MkSContract "LoopsWhile" sts ens vs fs k evs ers ms i r fb
    readSource = do
      src <- T.readFile sourceFile
      either (assertFailure . T.unpack . renderDiagnostic sourceFile) pure (parseProgram sourceFile src) :: IO Sprogram
    newW q = either (assertFailure . renderTypeError) pure (newWorld q)

onContracts :: ([Scontract] -> [Scontract]) -> Sprogram -> Sprogram
onContracts f (MkSProgram sts ens evs ers cs) = MkSProgram sts ens evs ers (f cs)
