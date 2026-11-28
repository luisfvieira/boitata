-- | A propriedade da F5: todo programa da EDSL passa no type checker
-- extraído. O gerador ("SolPbt.EDSL.Gen") monta contratos aleatórios só com a
-- API pública; a montagem e a elaboração extraída (com o type checker)
-- aceitam todo contrato gerado.
module Gen (genTests) where

import SolPbt.Core.Interp (elaborate)
import SolPbt.Core.World (newWorldFromSource, renderTypeError)
import SolPbt.EDSL.Gen (bucket, genProgram, stmtCount)
import Test.QuickCheck
import Test.Tasty
import Test.Tasty.QuickCheck (testProperty)

genTests :: TestTree
genTests = testGroup "programas gerados"
  [ testProperty "todo programa da EDSL passa no type checker extraído" $
      withNumTests 400 $ forAllBlind genProgram $ \case
        Left err -> counterexample ("montagem: " <> err) False
        Right p -> tabulate "comandos" [bucket (stmtCount p)] $ case elaborate p of
          Just _ -> property True
          Nothing -> counterexample
            (either renderTypeError (const "") (newWorldFromSource p) <> "\n" <> show p) False
  ]
