-- | A propriedade da F7 (ADR 0022): ler o texto impresso devolve a árvore,
-- @parseProgram (renderProgram p) == Right (canonical p)@.
--
-- Os programas vêm de dois geradores: os contratos aleatórios da EDSL
-- (bem tipados; @solpbt-edsl:gen@) e um gerador da forma concreta que cobre
-- a sintaxe toda, sem se preocupar com tipos (@try@, chamadas de baixo
-- nível, @receive@, @fallback@, @else@ pendente, strings com escapes,
-- interfaces, modificadores, formas não canônicas).
module RoundTrip (roundTripTests, genSurface) where

import Data.List (nub)
import qualified Data.Text as T
import SolPbt.Core.Interp
import SolPbt.EDSL.Gen (genProgram)
import SolPbt.Syntax (canonical, parseProgram, renderDiagnostic, renderProgram)
import Test.QuickCheck
import Test.Tasty
import Test.Tasty.QuickCheck (testProperty)

type Ident = String

roundTripTests :: TestTree
roundTripTests = testGroup "parse ∘ pretty = canonical"
  [ testProperty "contratos aleatórios da EDSL" $ withNumTests 300 $
      forAll genProgram $ \case
        Left err -> counterexample err False
        Right p -> roundTrip p
  , testProperty "forma concreta aleatória (sintaxe toda)" $ withNumTests 1000 $
      forAll genSurface roundTrip
  ]

roundTrip :: Sprogram -> Property
roundTrip p =
  let src = renderProgram p
  in counterexample (T.unpack src) $ case parseProgram "<impresso>" src of
       Left d -> counterexample (T.unpack (renderDiagnostic "<impresso>" d)) False
       Right q -> counterexample (firstDiff (show q) (show (canonical p))) (q == canonical p)

-- | O trecho em que as duas árvores (mostradas) começam a diferir.
firstDiff :: String -> String -> String
firstDiff x y =
  let k = length (takeWhile id (zipWith (==) x y))
      cut = take 300 . drop (max 0 (k - 120))
  in "lido:     ..." <> cut x <> "\nesperado: ..." <> cut y

-- * Gerador da forma concreta

-- | Nomes de cada categoria, distintos entre si e das palavras reservadas.
contracts, interfaces, structs, enums, members, fields, vars, funs, events, errors, modNames :: [Ident]
contracts = ["C1", "C2"]
interfaces = ["I1"]
structs = ["S1", "S2"]
enums = ["E1", "E2"]
members = ["M1", "M2", "M3"]
fields = ["fa", "fb", "fc", "length", "balance", "push"]
vars = ["a", "b", "x", "y", "total", "owner_", "$v", "_w"]
funs = ["f", "g", "run", "push", "pop"]
events = ["Ev1", "Ev2"]
errors = ["Er1", "Er2"]
modNames = ["onlyA", "guard"]

-- | Declarações de nível de arquivo (F13c): o enum é sempre declarado (@FE.V@
-- só é um membro de enum se @FE@ é declarado); os demais, às vezes.
fileStruct, fileEnum, fileEvent, fileError :: Ident
fileStruct = "FS"
fileEnum = "FE"
fileEvent = "FEv"
fileError = "FEr"

-- | Nomes qualificados @D.T@ (F13c). Todo contrato e interface declara os
-- enums, então @D.E@ é sempre um enum; @D.S@ é lido como construtor de
-- struct mesmo que @D@ não declare @S@.
qualify :: [Ident] -> Gen Ident
qualify xs = (\d x -> d <> "." <> x) <$> elements (contracts <> interfaces) <*> elements xs

qualStructs, qualEnums, enumNames, structNames :: Gen Ident
qualStructs = qualify structs
qualEnums = qualify enums
enumNames = frequency [(4, elements enums), (1, pure fileEnum), (2, qualEnums)]
structNames = frequency [(4, elements structs), (1, pure fileStruct), (2, qualStructs)]

genSurface :: Gen Sprogram
genSurface = do
  cs <- mapM genContract contracts
  i <- genInterface "I1"
  fsts <- sublistOf [fileStruct] >>= mapM (\s -> MkSStruct s <$> (pure <$> ((,) "fa" <$> genTy 1)))
  fevs <- sublistOf [fileEvent] >>= mapM (\x -> MkSEvent x <$> small ((,) <$> genTy 1 <*> arbitrary))
  fers <- sublistOf [fileError] >>= mapM (\x -> MkSError x <$> small (genTy 1))
  pure (MkSProgram fsts [MkSEnum fileEnum members] fevs fers (take 1 cs <> [i] <> drop 1 cs))

small :: Gen a -> Gen [a]
small g = do
  k <- choose (0, 3)
  vectorOf k g

genElem :: Gen Sty
genElem = oneof
  [ pure SyBool
  , SyUint . (* 8) <$> choose (1, 32)
  , SyInt . (* 8) <$> choose (1, 32)
  , SyBytes <$> choose (1, 32)
  , pure SyAddress
  , pure SyAddrPay
  ]

-- | Tipos sem localização (campos, variáveis de estado, eventos).
genTy :: Int -> Gen Sty
genTy d
  | d <= 0 = base
  | otherwise = frequency
      [ (4, base)
      , (1, SyMapping <$> oneof [genElem, pure SyString, SyNamed <$> oneof [enumNames, elements contracts]]
               <*> genTy (d - 1))
      , (1, SyArray <$> genTy (d - 1) <*> choose (1, 5))
      , (1, SyArrayC <$> genTy (d - 1) <*> genLen)
      , (1, SyDArray <$> genTy (d - 1))
      ]
  where base = frequency [ (4, genElem), (1, pure SyString)
                         , (2, SyNamed <$> oneof [structNames, enumNames, elements (contracts <> interfaces)]) ]

-- | O tamanho de um array dado por uma expressão constante (F13d): nunca só um
-- literal, que o parser lê como 'SyArray'; literais não negativos (o
-- negativo é lido como @-z@). Os nomes não são de variáveis do programa: uma
-- constante declarada depois do uso seria rejeitada pelo parser.
genLen :: Gen Slen
genLen = oneof
  [ LName <$> lenName
  , LUn <$> elements [UNeg, UBitNot] <*> sub
  , LBin <$> elements [BAdd, BSub, BMul, BDiv, BMod, BExp, BShl, BShr] <*> sub <*> sub ]
  where
    sub = frequency
      [ (3, LNum <$> choose (0, 1000))
      , (1, do z <- choose (0, 4096); extra <- choose (0, 2)
               pure (LHex z (toInteger (length (hexDigits z)) + extra)))
      , (2, LName <$> lenName)
      , (1, LUn UNeg . LName <$> lenName)
      , (1, LBin BMul <$> (LNum <$> choose (1, 9)) <*> (LName <$> lenName)) ]

lenName :: Gen Ident
lenName = elements ["LEN", "K2"]

-- | Tipo de local, parâmetro ou retorno: pode estar em @memory@; uma
-- @string@ está sempre (R-STRING-STORAGE).
genLocTy :: Gen Sty
genLocTy = do
  t <- genTy 2
  if t == SyString then pure (SyMem t) else frequency [(3, pure t), (1, pure (SyMem t))]

-- | Os bytes de um literal de string.
genBytes :: Gen String
genBytes = map toEnum <$> listOf (choose (0, 255 :: Int))

genName :: Gen Ident
genName = elements vars

genE :: Int -> Gen Sexpr
genE d
  | d <= 0 = leaf
  | otherwise = frequency
      [ (6, leaf)
      , (2, SxUn <$> elements [UNot, UNeg, UBitNot] <*> sub)
      , (4, SxBin <$> elements binops <*> sub <*> sub)
      , (1, SxAnd <$> sub <*> sub)
      , (1, SxOr <$> sub <*> sub)
      , (1, SxCond <$> sub <*> sub <*> sub)
      , (2, SxIndex <$> sub <*> sub)
      , (1, SxConv <$> genElem <*> sub)
      , (1, SxConv . SyNamed <$> oneof [enumNames, elements (contracts <> interfaces)] <*> sub)
      , (1, pure (SxConv SyAddress SxThis))
      , (1, SxMin <$> genElem)
      , (1, SxMax <$> oneof [genElem, SyNamed <$> enumNames])
      , (2, SxField <$> sub <*> elements fields)
      , (1, SxLength <$> sub)
      , (1, SxCall <$> oneof [elements funs, structNames] <*> small sub)
      , (1, SxNew <$> genTy 1 <*> sub)
      , (1, SxPayable <$> sub)
      , (1, SxBalance <$> sub)
      , (2, SxExt <$> sub <*> elements funs <*> opt sub <*> small sub)
      , (1, SxKeccak <$> arbitrary <*> small sub)
      ]
  where
    sub = genE (d `div` 2)
    leaf = frequency
      [ (2, SxBool <$> arbitrary)
      , (3, SxNum <$> oneof [choose (0, 1000), choose (-1000, -1), choose (0, 2 ^ (256 :: Int))])
      , (1, do z <- choose (0, 2 ^ (64 :: Int)); extra <- choose (0, 4)
               let d' = toInteger (length (hexDigits z)) + extra
               pure (SxHex z d'))
      , (4, SxName <$> genName)
      , (1, SxEnv <$> elements [EvSender, EvTimestamp, EvNumber, EvPrevrandao, EvValue, EvThis])
      , (1, SxEnumVal <$> enumNames <*> elements members)
      , (1, pure SxThis)
      , (1, SxStr <$> genBytes)
      ]
    binops = [BAdd, BSub, BMul, BDiv, BMod, BExp, BShl, BShr, BBitAnd, BBitOr, BBitXor, BEq, BNe, BLt, BLe, BGt, BGe]

hexDigits :: Integer -> String
hexDigits 0 = "0"
hexDigits z = go z ""
  where go 0 acc = acc
        go n acc = go (n `div` 16) ("0123456789abcdef" !! fromInteger (n `mod` 16) : acc)

opt :: Gen a -> Gen (Maybe a)
opt g = frequency [(2, pure Nothing), (1, Just <$> g)]

-- | Alvo de atribuição: um caminho a partir de uma variável.
genLv :: Gen Sexpr
genLv = do
  x <- SxName <$> genName
  k <- choose (0, 2 :: Int)
  go k x
  where
    go 0 e = pure e
    go k e = do
      e' <- oneof [SxField e <$> elements (filter (`notElem` ["length", "balance"]) fields), SxIndex e <$> genE 1]
      go (k - 1) e'

-- | Mensagem de @require@ e @revert@: um literal ou uma local (uma chamada
-- seria lida como erro customizado se tivesse o nome de um erro).
genMsg :: Gen (Maybe Sexpr)
genMsg = oneof [pure Nothing, Just . SxStr <$> genBytes, Just . SxName <$> genName]

genS :: Int -> Gen Sstmt
genS d = frequency $
  [ (3, SsDecl <$> genLocTy <*> genName <*> opt e)
  , (3, SsAssign <$> genLv <*> e)
  , (2, SsOpAssign <$> elements [BAdd, BSub, BMul, BDiv, BMod, BShl, BShr, BBitAnd, BBitOr, BBitXor] <*> genLv <*> e)
  , (1, SsCall <$> elements funs <*> small e)
  , (1, pure SsBreak)
  , (1, pure SsContinue)
  , (1, SsReturn <$> opt e)
  , (1, SsRequire <$> e <*> genMsg)
  , (1, SsRevert <$> genMsg)
  , (1, SsAssert <$> e)
  , (1, SsDelete <$> genLv)
  , (1, SsPush <$> genLv <*> opt e)
  , (1, SsPop <$> genLv)
  , (1, SsEmit <$> eventNames <*> small e)
  , (1, SsRevertErr <$> errorNames <*> small e)
  , (1, SsRequireErr <$> e <*> errorNames <*> small e)
  , (1, pure SsPlaceholder)
  , (1, SsExt <$> e <*> elements funs <*> opt e <*> small e)
  , (1, SsLow <$> elements [LtNone, LtDecl "ok", LtSet "ok"] <*> e <*> opt e)
    -- Tuplas (F13b): pelo menos um componente com nome; alvos distintos.
  , (1, do k <- choose (2, 4)
           ds <- vectorOf k (opt ((,) <$> genName <*> genLocTy)) `suchThat` any isJ
           SsDeclTup ds <$> genTup k)
  , (1, do k <- choose (2, 4)
           xs <- vectorOf k (opt genName) `suchThat` \xs -> any isJ xs && distinct [x | Just x <- xs]
           SsAssignTup xs <$> genTup k)
  , (1, do k <- choose (2, 4); SsReturnTup <$> vectorOf k e)
  ] <>
  if d <= 0 then [] else
  [ (2, SsBlock <$> small sub)
  , (1, SsUnchecked <$> small sub)
  , (3, SsIf <$> e <*> sub <*> frequency [(1, pure (SsBlock [])), (2, sub)])
  , (2, SsWhile <$> e <*> sub)
  , (1, genTry)
  ]
  where
    e = genE 3
    sub = genS (d - 1)
    eventNames = frequency [(4, elements events), (1, pure fileEvent), (1, qualify events)]
    errorNames = frequency [(4, elements errors), (1, pure fileError), (1, qualify errors)]
    genTry = do
      (ce, cp, ca) <- catches
      SsTry <$> e <*> elements funs <*> opt e <*> small e
        <*> small ((,) <$> opt genName <*> genLocTy) <*> small sub
        <*> pure ce <*> pure cp <*> pure ca
    -- Pelo menos uma cláusula @catch@.
    catches = ((,,) <$> opt ((,) <$> opt genName <*> small sub) <*> opt ((,) <$> opt genName <*> small sub)
                    <*> opt (small sub))
      `suchThat` \(x, y, z) -> or [isJ x, isJ y, isJ z]
    isJ = maybe False (const True)
    distinct ys = length ys == length (nub ys)
    genTup k = oneof
      [ TuList <$> vectorOf k e
      , TuCall <$> oneof [SxCall <$> elements funs <*> small e, SxExt <$> e <*> elements funs <*> opt e <*> small e] ]

genBody :: Gen [Sstmt]
genBody = small (genS 3)

genVis :: Gen Visibility
genVis = elements [Public, External, Internal, Private]

genMut :: Gen Mutability
genMut = elements [Pure, View, Payable, Nonpayable]

genParams :: Gen [(Ident, Sty)]
genParams = small ((,) <$> frequency [(4, genName), (1, pure "")] <*> genLocTy)

genModInv :: Gen (Ident, [Sexpr])
genModInv = (,) <$> elements modNames <*> small (genE 2)

genFun :: Ident -> Gen Sfun_decl
genFun n = MkSFun n <$> genParams <*> genParams <*> genVis <*> genMut <*> genBody <*> small genModInv

genSpecial :: Gen Sfun_decl
genSpecial = MkSFun "" [] [] <$> genVis <*> genMut <*> genBody <*> small genModInv

genContract :: Ident -> Gen Scontract
genContract n = do
  sts <- sublistOf' structs >>= mapM (\s -> MkSStruct s <$> fieldList)
  -- Todo contrato declara os enums: @E.V@ só é um membro de enum se @E@ é declarado.
  let ens = allEnums
  vs <- small (MkSVar <$> genName <*> genTy 2 <*> elements [Public, Internal, Private] <*> opt (genE 3)
                 <*> elements [VkVar, VkConst, VkImmut])
  fs <- sublistOf' funs >>= mapM genFun
  ctor <- opt (MkSCtor <$> genParams <*> genBody <*> small genModInv <*> arbitrary)
  evs <- sublistOf' events >>= mapM (\x -> MkSEvent x <$> small ((,) <$> genTy 1 <*> arbitrary))
  ers <- sublistOf' errors >>= mapM (\x -> MkSError x <$> small (genTy 1))
  ms <- sublistOf' modNames >>= mapM (\x -> MkSMod x <$> genParams <*> genBody)
  recv <- opt genSpecial
  fb <- opt genSpecial
  pure (MkSContract n sts ens vs fs ctor evs ers ms False recv fb)
  where
    fieldList = do
      k <- choose (1, 3)
      take k <$> shuffle fields >>= mapM (\fl -> (fl,) <$> genTy 1)

genInterface :: Ident -> Gen Scontract
genInterface n = do
  fs <- sublistOf' funs >>= mapM (\f -> MkSFun f <$> genParams <*> genParams <*> pure External <*> genMut
                                          <*> pure [] <*> small genModInv)
  evs <- sublistOf' events >>= mapM (\x -> MkSEvent x <$> small ((,) <$> genTy 1 <*> arbitrary))
  -- Desde a F13c, interfaces declaram structs, enums, eventos e erros.
  sts <- sublistOf' structs >>= mapM (\s -> MkSStruct s <$> (pure <$> ((,) "fa" <$> genTy 1)))
  ers <- sublistOf' errors >>= mapM (\x -> MkSError x <$> small (genTy 1))
  pure (MkSContract n sts allEnums [] fs Nothing evs ers [] True Nothing Nothing)

allEnums :: [Senum_decl]
allEnums = [MkSEnum x members | x <- enums]

sublistOf' :: [a] -> Gen [a]
sublistOf' = sublistOf
