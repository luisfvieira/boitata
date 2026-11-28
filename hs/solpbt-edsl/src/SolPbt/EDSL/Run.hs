-- | A EDSL e o núcleo (F5, ADR 0020): a elaboração extraída do programa
-- montado e a criação do mundo pela API "SolPbt.Core.World".
module SolPbt.EDSL.Run
  ( compileProgram
  , elaborateProgram
  , newWorldEdsl
  ) where

import SolPbt.Core.Interp (Program, Sprogram, elaborate)
import SolPbt.Core.World (World, newWorldFromSource, renderTypeError)
import SolPbt.EDSL.Decl

-- | A forma concreta do programa (com os erros residuais da montagem).
compileProgram :: [AnyContract] -> Either String Sprogram
compileProgram = program

-- | O programa anotado: a montagem seguida da elaboração e do type checker
-- extraídos. Uma falha da elaboração num programa montado é um erro da EDSL
-- (a propriedade da F5 diz que não acontece).
elaborateProgram :: [AnyContract] -> Either String Program
elaborateProgram cs = do
  p <- program cs
  maybe (Left "erro interno da EDSL: o programa montado não passa na elaboração") Right (elaborate p)

newWorldEdsl :: [AnyContract] -> Either String World
newWorldEdsl cs = do
  p <- program cs
  either (Left . renderTypeError) Right (newWorldFromSource p)
