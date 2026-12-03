{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE OverloadedRecordDot #-}
{-# LANGUAGE RecursiveDo #-}

-- | Gerador de contratos aleatórios da EDSL, só com a API pública
-- ("SolPbt.EDSL"). As testemunhas de tipo ('TyW', 'EffW', 'PermW', 'MutW')
-- existem para que cada combinador seja usado num tipo concreto, onde o
-- compilador Haskell confere as restrições da EDSL. É a base da propriedade
-- da F5 (todo programa da EDSL passa no type checker extraído; ADR 0020) e
-- dos programas que o pretty-printer imprime para o solc (F6, ADR 0021).
module SolPbt.EDSL.Gen (genPlans, buildContract, genProgram, stmtCount, bucket) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)
import qualified Prelude as P

import Data.Kind (Type)
import Data.List (isPrefixOf, tails)
import Data.Maybe (catMaybes, isJust)
import Data.Type.Equality ((:~:) (..))
import SolPbt.Core.Interp (Sprogram)
import SolPbt.EDSL
import Test.QuickCheck hiding ((.&.))

data G

data Color = Red | Green | Blue
  deriving (Eq, Show, Enum, Bounded)

-- | De nível de arquivo (F13c, ADR 0033), como o erro @Er@: os programas
-- gerados também exercitam as declarações de nível de arquivo.
instance SolEnum Color where
  type EnumScope Color = 'FileScope

data Point

instance SolStruct Point where
  type Fields Point = '[ "x" ::: UInt256, "y" ::: Int8, "tag" ::: Bytes4, "color" ::: EnumOf Color ]

-- * Testemunhas

data TyW t where
  WBool :: TyW Bool
  WU8 :: TyW UInt8
  WU256 :: TyW UInt256
  WI8 :: TyW Int8
  WI256 :: TyW Int256
  WB1 :: TyW Bytes1
  WB4 :: TyW Bytes4
  WB20 :: TyW Bytes20
  WB32 :: TyW Bytes32
  WAddr :: TyW Address
  WColor :: TyW (EnumOf Color)

data SomeTy where
  SomeTy :: TyW t -> SomeTy

allTys :: [SomeTy]
allTys = [SomeTy WBool, SomeTy WU8, SomeTy WU256, SomeTy WI8, SomeTy WI256, SomeTy WB1, SomeTy WB4,
          SomeTy WB20, SomeTy WB32, SomeTy WAddr, SomeTy WColor]

eqTy :: TyW a -> TyW b -> Maybe (a :~: b)
eqTy a b = case (a, b) of
  (WBool, WBool) -> Just Refl
  (WU8, WU8) -> Just Refl
  (WU256, WU256) -> Just Refl
  (WI8, WI8) -> Just Refl
  (WI256, WI256) -> Just Refl
  (WB1, WB1) -> Just Refl
  (WB4, WB4) -> Just Refl
  (WB20, WB20) -> Just Refl
  (WB32, WB32) -> Just Refl
  (WAddr, WAddr) -> Just Refl
  (WColor, WColor) -> Just Refl
  _ -> Nothing

sameTy :: TyW a -> TyW b -> Bool
sameTy a b = maybe False (const True) (eqTy a b)

data Dict c where
  Dict :: c => Dict c

-- | O que todo tipo valor do gerador satisfaz.
data VD t where
  VD :: (ValueType t, WordType t, Decl0Ok t, LitEff t ~ ConstE, Src 'LStore t ~ t, MemOf t ~ t,
         NoMemParams '[t], TupleComps '[t, t],
         AssignOk 'LStore t (Sx 'PMut '[] 'False 'False)) => VD t

vd :: TyW t -> VD t
vd = \case
  WBool -> VD
  WU8 -> VD
  WU256 -> VD
  WI8 -> VD
  WI256 -> VD
  WB1 -> VD
  WB4 -> VD
  WB20 -> VD
  WB32 -> VD
  WAddr -> VD
  WColor -> VD

data IntD t where
  IntD :: (IntType t, OrderedType t, IntOrBytes t) => IntD t

intD :: TyW t -> Maybe (IntD t)
intD = \case
  WU8 -> Just IntD
  WU256 -> Just IntD
  WI8 -> Just IntD
  WI256 -> Just IntD
  _ -> Nothing

data SignedD t where
  SignedD :: SignedType t => SignedD t

signedD :: TyW t -> Maybe (SignedD t)
signedD = \case
  WI8 -> Just SignedD
  WI256 -> Just SignedD
  _ -> Nothing

data BitD t where
  BitD :: IntOrBytes t => BitD t

bitD :: TyW t -> Maybe (BitD t)
bitD = \case
  WU8 -> Just BitD
  WU256 -> Just BitD
  WI8 -> Just BitD
  WI256 -> Just BitD
  WB1 -> Just BitD
  WB4 -> Just BitD
  WB20 -> Just BitD
  WB32 -> Just BitD
  _ -> Nothing

data OrdD t where
  OrdD :: OrderedType t => OrdD t

ordD :: TyW t -> Maybe (OrdD t)
ordD = \case
  WBool -> Nothing
  WU8 -> Just OrdD
  WU256 -> Just OrdD
  WI8 -> Just OrdD
  WI256 -> Just OrdD
  WB1 -> Just OrdD
  WB4 -> Just OrdD
  WB20 -> Just OrdD
  WB32 -> Just OrdD
  WAddr -> Just OrdD
  WColor -> Just OrdD

data MinMaxD t where
  MinMaxD :: MinMaxType t => MinMaxD t

minMaxD :: TyW t -> Maybe (MinMaxD t)
minMaxD = \case
  WU8 -> Just MinMaxD
  WU256 -> Just MinMaxD
  WI8 -> Just MinMaxD
  WI256 -> Just MinMaxD
  WColor -> Just MinMaxD
  _ -> Nothing

-- | Uma conversão permitida para @b@.
data Conv b where
  Conv :: ConvOk a b => TyW a -> Conv b

convsTo :: TyW b -> [Conv b]
convsTo = \case
  WBool -> [Conv WBool]
  WU8 -> [Conv WU8, Conv WU256, Conv WI8, Conv WB1, Conv WColor]
  WU256 -> [Conv WU8, Conv WU256, Conv WI256, Conv WColor]
  WI8 -> [Conv WI8, Conv WI256, Conv WU8]
  WI256 -> [Conv WI8, Conv WI256, Conv WU256]
  WB1 -> [Conv WB1, Conv WB4, Conv WU8]
  WB4 -> [Conv WB1, Conv WB4, Conv WB20]
  WB20 -> [Conv WB4, Conv WB20, Conv WB32, Conv WAddr]
  WB32 -> [Conv WB20, Conv WB32, Conv WU256]
  WAddr -> [Conv WAddr, Conv WB20]
  WColor -> [Conv WU8, Conv WU256, Conv WColor]

-- | Efeitos das expressões geradas (sem @msg.value@: as funções geradas são
-- públicas e não @payable@).
data EffW (e :: Eff) where
  ECW :: EffW ConstE
  EPW :: EffW PureE
  EVW :: EffW ViewE

data JoinW a b where
  JoinW :: EffW (Join a b) -> JoinW a b

joinE :: EffW a -> EffW b -> JoinW a b
joinE a b = case (a, b) of
  (ECW, ECW) -> JoinW ECW
  (ECW, EPW) -> JoinW EPW
  (ECW, EVW) -> JoinW EVW
  (EPW, ECW) -> JoinW EPW
  (EPW, EPW) -> JoinW EPW
  (EPW, EVW) -> JoinW EVW
  (EVW, ECW) -> JoinW EVW
  (EVW, EPW) -> JoinW EVW
  (EVW, EVW) -> JoinW EVW

-- | @j a b k@: continua com a testemunha de @Join a b@.
j2 :: EffW a -> EffW b -> (EffW (Join a b) -> r) -> r
j2 a b k = case joinE a b of JoinW c -> k c

data PermW (p :: Perm) where
  PPureW :: PermW 'PPure
  PViewW :: PermW 'PView
  PMutW :: PermW 'PMut

-- | O contexto dos comandos gerados.
type Sx p rs lp uk = 'SCtx G p 'False rs lp uk 'False

effOk :: forall rs lp uk e p. EffW e -> PermW p -> Maybe (Dict (EffOk e (Sx p rs lp uk)))
effOk e p = case (e, p) of
  (ECW, PPureW) -> Just Dict
  (ECW, PViewW) -> Just Dict
  (ECW, PMutW) -> Just Dict
  (EPW, PPureW) -> Just Dict
  (EPW, PViewW) -> Just Dict
  (EPW, PMutW) -> Just Dict
  (EVW, PViewW) -> Just Dict
  (EVW, PMutW) -> Just Dict
  (EVW, PPureW) -> Nothing

viewOk :: PermW p -> Bool
viewOk PPureW = False
viewOk _ = True

isMut :: PermW p -> Maybe (p :~: 'PMut)
isMut = \case
  PMutW -> Just Refl
  _ -> Nothing

data MutW m where
  MWPure :: MutW 'MPure
  MWView :: MutW 'MView
  MWNon :: MutW 'MNonpayable

eqMut :: MutW a -> MutW b -> Maybe (a :~: b)
eqMut a b = case (a, b) of
  (MWPure, MWPure) -> Just Refl
  (MWView, MWView) -> Just Refl
  (MWNon, MWNon) -> Just Refl
  _ -> Nothing

-- | O que a declaração de uma função pública gerada exige da mutabilidade.
data MutD m where
  MutD :: (IsPayable m ~ 'False, PermLe 'PPure (PermOf m) ~ 'True)
       => MutS m -> PermW (PermOf m) -> MutD m

mutD :: MutW m -> MutD m
mutD = \case
  MWPure -> MutD pureFn PPureW
  MWView -> MutD view PViewW
  MWNon -> MutD nonpayable PMutW

-- | Uma chamada a uma função de mutabilidade @m@ cabe num contexto que altera o
-- estado.
withMutC :: MutW m -> (PermLe (PermOf m) 'PMut ~ 'True => r) -> r
withMutC m k = case m of
  MWPure -> k
  MWView -> k
  MWNon -> k

-- | Uma função @pure@ cabe em qualquer contexto.
withPureC :: PermW p -> (PermLe 'PPure p ~ 'True => r) -> r
withPureC p k = case p of
  PPureW -> k
  PViewW -> k
  PMutW -> k

data BoolW (b :: Bool) where
  TrueW :: BoolW 'True
  FalseW :: BoolW 'False

bool :: Gen Bool
bool = arbitrary

isTrueW :: BoolW b -> Bool
isTrueW TrueW = True
isTrueW FalseW = False

data RetW (rs :: [Type]) where
  NoRet :: RetW '[]
  OneRet :: TyW r -> RetW '[r]

-- * Contexto

data AE t where
  AE :: EffW e -> Exp G e l t -> AE t

data SomeLocal where
  SomeLocal :: TyW t -> Exp G PureE 'LLocal t -> SomeLocal

-- | Funções com um parâmetro e um retorno, que podem ser chamadas.
data SomeFn where
  SomeFn :: TyW p -> TyW r -> MutW m -> Fn G '[p] '[r] 'VPublic m -> SomeFn

-- | A assinatura de uma função já gerada, e a posição dela em 'stFns'.
data FnSig where
  FnSig :: Int -> TyW p -> TyW r -> MutW m -> FnSig

-- | O que o contrato gerado declara (os handles vêm do construtor).
data St = St
  { stVars :: forall t. TyW t -> Exp G ViewE 'LStore t
  , stMap :: Exp G ViewE 'LStore (Mapping Address UInt256)
  , stArr :: Exp G ViewE 'LStore (Array UInt8 3)
  , stDyn :: Exp G ViewE 'LStore (DArray UInt256)
  , stPt :: Exp G ViewE 'LStore (Struct Point)
  , stPts :: Exp G ViewE 'LStore (Mapping UInt256 (Struct Point))
  , stCU :: Exp G ConstE 'R UInt256
  , stCI :: Exp G ConstE 'R Int8
  , stCDiv :: Exp G ConstE 'R UInt256
  , stEv :: Event G '[Indexed Address, UInt256]
  , stErr :: ErrorH G '[UInt256]
  , stNonzero :: Modifier G '[UInt256] 'PPure 'False
  , stNotSelf :: Modifier G '[] 'PView 'False
  , stFns :: [SomeFn]
  , stPair :: Fn G '[UInt256, Int8] '[UInt256, Int8] 'VInternal 'MPure
    -- ^ dois retornos (F13b, ADR 0032)
  , stPairExt :: Fn G '[UInt256, Int8] '[UInt256, Int8] 'VPublic 'MView
  }

-- | O contexto de execução de um trecho gerado: os handles e as locais em
-- escopo (a mais recente primeiro).
type R = (St, [SomeLocal])

-- | Os tipos das locais em escopo, na ordem de 'R'.
type SEnv = [SomeTy]

local' :: R -> Int -> TyW t -> Exp G PureE 'LLocal t
local' (_, env) i w = case env !! i of
  SomeLocal w' x -> case eqTy w' w of
    Just Refl -> x
    Nothing -> error "gerador: local com o tipo errado"

fnAt :: St -> Int -> TyW p -> TyW r -> MutW m -> Fn G '[p] '[r] 'VPublic m
fnAt st i p r m = case stFns st !! i of
  SomeFn p' r' m' f -> case (eqTy p' p, eqTy r' r, eqMut m' m) of
    (Just Refl, Just Refl, Just Refl) -> f
    _ -> error "gerador: função com a assinatura errada"

-- * Expressões

type GE t = R -> AE t

genLit :: TyW t -> Gen (Exp G ConstE 'R t)
genLit w = case w of
  WBool -> lit <$> arbitrary
  WU8 -> lit . UInt <$> intIn 0 255
  WU256 -> lit . UInt <$> intIn 0 (2 P.^ (256 :: Int) P.- 1)
  WI8 -> lit . SInt <$> intIn (-128) 127
  WI256 -> lit . SInt <$> intIn (P.negate (2 P.^ (255 :: Int))) (2 P.^ (255 :: Int) P.- 1)
  WB1 -> lit . BytesN <$> intIn 0 255
  WB4 -> lit . BytesN <$> intIn 0 (2 P.^ (32 :: Int) P.- 1)
  WB20 -> lit . BytesN <$> intIn 0 (2 P.^ (160 :: Int) P.- 1)
  WB32 -> lit . BytesN <$> intIn 0 (2 P.^ (256 :: Int) P.- 1)
  WAddr -> lit . Address <$> intIn 0 (2 P.^ (160 :: Int) P.- 1)
  WColor -> lit . EnumOf <$> elements [minBound .. maxBound]

-- | Um inteiro na faixa, com viés para as bordas.
intIn :: Integer -> Integer -> Gen Integer
intIn lo hi = frequency
  [ (3, elements (filter (\z -> lo P.<= z P.&& z P.<= hi) [lo, hi, 0, 1, lo P.+ 1, hi P.- 1]))
  , (5, choose (lo, hi))
  , (2, choose (max lo (-100), min hi 100)) ]

constOf :: St -> TyW t -> Maybe (Exp G ConstE 'R t)
constOf st = \case
  WU256 -> Just (stCDiv st + stCU st)
  WI8 -> Just (stCI st)
  _ -> Nothing

hasConst :: TyW t -> Bool
hasConst = \case
  WU256 -> True
  WI8 -> True
  _ -> False

envOf :: TyW t -> Maybe (Gen (Exp G ViewE 'R t))
envOf = \case
  WAddr -> Just (elements [sender, self])
  WU256 -> Just (elements [timestamp, blockNumber, prevrandao])
  _ -> Nothing

-- | Uma expressão do tipo @t@ cujo efeito cabe em @p@.
genExp :: forall p t. PermW p -> [FnSig] -> SEnv -> TyW t -> Int -> Gen (GE t)
genExp p fns senv w d = case vd w of
  VD -> genExpV p fns senv w d

genExpV :: forall p t. (ValueType t, WordType t, LitEff t ~ ConstE)
        => PermW p -> [FnSig] -> SEnv -> TyW t -> Int -> Gen (GE t)
genExpV p fns senv w d = frequency (concat
    [ [(3, (\x _ -> AE ECW x) <$> genLit w)]
    , [ (4, elements [\r -> AE EPW (local' r i w) | (i, SomeTy w') <- zip [0 :: Int ..] senv, sameTy w' w])
      | any (\(SomeTy w') -> sameTy w' w) senv ]
    , [(2, pure (\(st, _) -> AE EVW (stVars st w))) | viewOk p]
    , [(1, pure (\(st, _) -> maybe (error "constante") (AE ECW) (constOf st w))) | hasConst w]
    , [(1, maybe (error "ambiente") (fmap (\x _ -> AE EVW x)) (envOf w)) | viewOk p, isJust (envOf w)]
    , [(1, minMaxG) | isJust (minMaxD w)]
    , [(d, compound) | d P.> 0]
    ])
  where
    sub :: TyW u -> Gen (GE u)
    sub u = genExp p fns senv u (d `div` 2)
    compound = oneof (concat
      [ [arith | isJust (intD w)]
      , [powE | isJust (intD w)]
      , [bits | isJust (bitD w)]
      , [shift | isJust (bitD w)]
      , [negE | isJust (signedD w)]
      , [bnotE | isJust (bitD w)]
      , [convE]
      , [condE]
      , [cmpE | sameTy w WBool]
      , [logicE | sameTy w WBool]
      , [notE | sameTy w WBool]
      , [byteAtE | sameTy w WB1]
      , [bytesLenE | sameTy w WU8]
      , [storageRead | viewOk p]
      , [callE | P.not (null callables)]
      , [extE | viewOk p, P.not (null extCallables)]
      , [balanceE | viewOk p, sameTy w WU256]
      , [lenE | viewOk p, sameTy w WU256]
      , [memStructE | sameTy w WI8]
      , [keccakE | sameTy w WB32]
      ])
    bin2 :: (forall e1 e2 l1 l2. Exp G e1 l1 t -> Exp G e2 l2 t -> Exp G (Join e1 e2) 'R t) -> Gen (GE t)
    bin2 op = do
      a <- sub w
      b <- sub w
      pure (\r -> case (a r, b r) of
        (AE ea x, AE eb y) -> j2 ea eb (\ej -> AE ej (op x y)))
    arith = case intD w of
      Just IntD -> do
        k <- choose (0 :: Int, 4)
        bin2 (\x y -> case k of
                        0 -> x + y
                        1 -> x - y
                        2 -> x * y
                        3 -> x / y
                        _ -> x % y)
      Nothing -> discard
    bits = case bitD w of
      Just BitD -> do
        k <- choose (0 :: Int, 2)
        bin2 (\x y -> case k of
                        0 -> x .&. y
                        1 -> x .|. y
                        _ -> x .^. y)
      Nothing -> discard
    powE = case intD w of
      Just IntD -> do
        a <- sub w
        b <- sub WU8
        pure (\r -> case (a r, b r) of
          (AE ea x, AE eb y) -> j2 ea eb (\ej -> AE ej (x ** y)))
      Nothing -> discard
    shift = case bitD w of
      Just BitD -> do
        a <- sub w
        b <- sub WU8
        left <- bool
        pure (\r -> case (a r, b r) of
          (AE ea x, AE eb y) -> j2 ea eb (\ej -> AE ej (if left then shl x y else shr x y)))
      Nothing -> discard
    negE = case signedD w of
      Just SignedD -> (\a r -> case a r of AE e x -> AE e (neg x)) <$> sub w
      Nothing -> discard
    bnotE = case bitD w of
      Just BitD -> (\a r -> case a r of AE e x -> AE e (bnot x)) <$> sub w
      Nothing -> discard
    convE = do
      Conv src <- elements (convsTo w)
      case vd src of
        VD -> (\a r -> case a r of AE e x -> AE e (conv x)) <$> sub src
    condE = do
      c <- sub WBool
      a <- sub w
      b <- sub w
      pure (\r -> case (c r, a r, b r) of
        (AE ec xc, AE ea xa, AE eb xb) -> j2 ea eb (\eab -> j2 ec eab (\ej -> AE ej (cond xc xa xb))))
    minMaxG = case minMaxD w of
      Just MinMaxD -> elements [\_ -> AE ECW typeMin, \_ -> AE ECW typeMax]
      Nothing -> discard
    cmpE = case eqTy w WBool of
     Nothing -> discard
     Just Refl -> do
      SomeTy u <- elements allTys
      case vd u of
        VD -> do
          a <- sub u
          b <- sub u
          k <- choose (0 :: Int, 5)
          pure (\r -> case (a r, b r) of
            (AE ea x, AE eb y) -> j2 ea eb (\ej -> AE ej (case (ordD u, k) of
              (_, 0) -> x == y
              (Just OrdD, 2) -> x < y
              (Just OrdD, 3) -> x <= y
              (Just OrdD, 4) -> x > y
              (Just OrdD, 5) -> x >= y
              _ -> x /= y)))
    logicE = case eqTy w WBool of
     Nothing -> discard
     Just Refl -> do
      a <- sub WBool
      b <- sub WBool
      isAnd <- bool
      pure (\r -> case (a r, b r) of
        (AE ea x, AE eb y) -> j2 ea eb (\ej -> AE ej (if isAnd then x && y else x || y)))
    notE = case eqTy w WBool of
      Nothing -> discard
      Just Refl -> (\a r -> case a r of AE e x -> AE e (not x)) <$> sub WBool
    byteAtE = case eqTy w WB1 of
     Nothing -> discard
     Just Refl -> do
      b <- sub WB4
      i <- sub WU256
      pure (\r -> case (b r, i r) of
        (AE eb x, AE ei y) -> j2 ei ECW (\eim -> j2 eb eim (\e1 -> j2 e1 ECW (\ej -> AE ej (x ! (y % 4))))))
    -- b.length de um bytesM (F13d): b é avaliado, com os efeitos dele.
    bytesLenE = case eqTy w WU8 of
     Nothing -> discard
     Just Refl -> do
      k <- choose (0 :: Int, 1)
      if k P.== 0
        then (\a r -> case a r of AE e x -> AE e (bytesLen x)) <$> sub WB4
        else (\a r -> case a r of AE e x -> AE e (bytesLen x)) <$> sub WB32
    storageRead = case w of
      WU256 -> do
        k <- sub WAddr
        i <- sub WU256
        oneof
          [ pure (\r@(st, _) -> case k r of
              AE ek x -> j2 EVW ek (\e1 -> j2 e1 EVW (\ej -> AE ej (stMap st ! x))))
          , pure (\r@(st, _) -> case i r of
              AE ei y -> j2 EVW ei (\e1 -> j2 e1 EVW (\ej -> AE ej (stDyn st ! y))))
          , pure (\(st, _) -> AE EVW (stPt st).x)
          , pure (\r@(st, _) -> case i r of
              AE ei y -> j2 EVW ei (\e1 -> j2 e1 EVW (\e2 -> j2 e2 EVW (\ej -> AE ej (stPts st ! y).x)))) ]
      WU8 -> do
        i <- sub WU256
        pure (\r@(st, _) -> case i r of
          AE ei y -> j2 ei ECW (\e0 -> j2 EVW e0 (\e1 -> j2 e1 EVW (\ej -> AE ej (stArr st ! (y % 3))))))
      WI8 -> pure (\(st, _) -> AE EVW (stPt st).y)
      WB4 -> pure (\(st, _) -> AE EVW (stPt st).tag)
      WColor -> pure (\(st, _) -> AE EVW (stPt st).color)
      _ -> (\x _ -> AE ECW x) <$> genLit w
    callables = [s | s@(FnSig _ _ r m) <- fns, sameTy r w, case m of
                                                         MWPure -> True
                                                         MWView -> viewOk p
                                                         MWNon -> False]
    extCallables = [s | s@(FnSig _ _ r m) <- fns, sameTy r w, case m of
                                                            MWNon -> False
                                                            _ -> True]
    callE = do
      FnSig i pw rw m <- elements callables
      case (vd pw, eqTy rw w) of
        (VD, Just Refl) -> do
          a <- sub pw
          pure (\r@(st, _) -> case a r of
            AE ea x -> case m of
              MWPure -> j2 ea EPW (\ej -> AE ej (call (fnAt st i pw rw m) x))
              MWView -> j2 ea EVW (\ej -> AE ej (call (fnAt st i pw rw m) x))
              MWNon -> error "gerador: chamada a uma função que altera o estado")
        _ -> discard
    extE = do
      FnSig i pw rw m <- elements extCallables
      case (vd pw, eqTy rw w) of
        (VD, Just Refl) -> do
          a <- sub pw
          pure (\r@(st, _) -> case a r of
            AE ea x -> j2 EVW ea (\e1 -> case m of
              MWPure -> j2 e1 EPW (\ej -> AE ej (ext this (fnAt st i pw rw m) x))
              MWView -> j2 e1 EVW (\ej -> AE ej (ext this (fnAt st i pw rw m) x))
              MWNon -> error "gerador: chamada estática a uma função que altera o estado"))
        _ -> discard
    balanceE = case eqTy w WU256 of
     Nothing -> discard
     Just Refl -> do
      a <- sub WAddr
      pure (\r -> case a r of AE ea x -> j2 ea EVW (\ej -> AE ej (balance x)))
    lenE = case eqTy w WU256 of
      Nothing -> discard
      Just Refl -> pure (\(st, _) -> AE EVW (len (stDyn st)))
    -- keccak256(abi.encode*(...)) com até três argumentos de tipos quaisquer (ADR 0026);
    -- só os argumentos usados são gerados
    keccakE = case eqTy w WB32 of
     Nothing -> discard
     Just Refl -> do
      packed <- bool
      n <- choose (0 :: Int, 3)
      let kf :: KeccakArgs G tup => tup -> Exp G (ArgsEff tup) 'R (BytesN 32)
          kf = if packed then keccak256Packed else keccak256
          arg :: (forall u. (ValueType u, WordType u) => GE u -> Gen k) -> Gen k
          arg k = do
            SomeTy u <- elements allTys
            case vd u of VD -> sub u >>= k
      case n of
        0 -> pure (\_ -> AE ECW (kf ()))
        1 -> arg (\a -> pure (\r -> case a r of AE ea x -> AE ea (kf x)))
        2 -> arg (\a -> arg (\b -> pure (\r -> case (a r, b r) of
               (AE ea x, AE eb y) -> j2 ea eb (\ej -> AE ej (kf (x, y))))))
        _ -> arg (\a -> arg (\b -> arg (\c -> pure (\r -> case (a r, b r, c r) of
               (AE ea x, AE eb y, AE ec z) -> j2 eb ec (\ebc -> j2 ea ebc (\ej -> AE ej (kf (x, y, z))))))))
    memStructE = case eqTy w WI8 of
     Nothing -> discard
     Just Refl -> do
      x <- sub WU256
      y <- sub WI8
      pure (\r -> case (x r, y r) of
        (AE ex ux, AE ey uy) -> j2 ey ECW (\e1 -> j2 ex e1 (\e2 -> j2 EPW e2 (\e3 -> j2 e3 EPW (\ej ->
          AE ej (struct @Point (ux, uy, lit (BytesN 0xdeadbeef), enumLit Green)).y)))))

-- * Comandos

type GS p rs lp uk = R -> Code (Sx p rs lp uk) ()

-- | Comandos num contexto de permissão @p@, com retornos @rs@, dentro de laço
-- (@lp@) e de @unchecked@ (@uk@).
genStmts :: forall p rs lp uk. PermW p -> RetW rs -> BoolW lp -> BoolW uk -> [FnSig] -> SEnv -> Int
         -> Gen (GS p rs lp uk)
genStmts p rw lpw ukw fns senv n
  | n P.<= 0 = pure (\_ -> pure ())
  | otherwise = frequency (concat
      [ [(4, declare)]
      , [(2, declare0)]
      , [(3, assignLocal) | P.not (null senv)]
      , [(3, assignState) | isJust (isMut p)]
      , [(2, ifS)]
      , [(1, whileS)]
      , [(1, breakS) | isTrueW lpw]
      , [(1, uncheckedS) | P.not (isTrueW ukw)]
      , [(2, requireS)]
      , [(1, revertS)]
      , [(1, retS)]
      , [(2, emitS) | isJust (isMut p)]
      , [(1, memS)]
      , [(1, lowS) | isJust (isMut p)]
      , [(1, callS) | isJust (isMut p), P.not (null fns)]
      , [(1, tryS) | isJust (isMut p), P.not (null fns)]
      , [(1, tupDeclS)]
      , [(1, tupSwapS) | P.not (null sameTyPairs)]
      , [(1, tupAssignCallS) | isJust (isMut p)]
      ])
  where
    rest :: SEnv -> Gen (GS p rs lp uk)
    rest senv' = genStmts p rw lpw ukw fns senv' (n P.- 1)
    nestedS :: BoolW lp' -> BoolW uk' -> SEnv -> Gen (GS p rs lp' uk')
    nestedS lp' uk' senv' = genStmts p rw lp' uk' fns senv' (n `div` 2)
    expr :: TyW t -> Gen (GE t)
    expr w = genExp p fns senv w 4
    withEff :: EffW e -> (EffOk e (Sx p rs lp uk) => r) -> r
    withEff e k = case effOk @rs @lp @uk e p of
      Just Dict -> k
      Nothing -> error "gerador: efeito fora do contexto"
    declare = do
      SomeTy w <- elements allTys
      case vd w of
        VD -> do
          e <- expr w
          k <- rest (SomeTy w : senv)
          pure (\r@(st, env) -> case e r of
            AE ee x -> withEff ee $ do
              v <- local "l" x
              k (st, SomeLocal w v : env))
    declare0 = do
      SomeTy w <- elements allTys
      case vd w of
        VD -> do
          k <- rest (SomeTy w : senv)
          pure (\(st, env) -> do
            v <- localOf w "z"
            k (st, SomeLocal w v : env))
    assignLocal = do
      (i, SomeTy w) <- elements (zip [0 :: Int ..] senv)
      case vd w of
        VD -> do
          e <- expr w
          compound <- bool
          k <- rest senv
          pure (\r -> case e r of
            AE ee x -> withEff ee $ withEff EPW $ do
              let v = local' r i w
              case (intD w, compound) of
                (Just IntD, True) -> v += x
                _ -> v .= x
              k r)
    assignState = case isMut p of
      Nothing -> discard
      Just Refl -> do
        target <- choose (0 :: Int, 6)
        k <- rest senv
        case target of
          0 -> do
            SomeTy w <- elements allTys
            case vd w of
              VD -> do
                e <- expr w
                pure (\r@(st, _) -> case e r of
                  AE ee x -> withEff ee $ withEff EVW $ (stVars st w .= x) >> k r)
          1 -> do
            a <- expr WAddr
            e <- expr WU256
            pure (\r@(st, _) -> case (a r, e r) of
              (AE ea xa, AE ee xe) -> j2 EVW ea (\e1 -> j2 e1 EVW (\e2 ->
                withEff e2 $ withEff ee $ (stMap st ! xa += xe) >> k r)))
          2 -> do
            e <- expr WU256
            pure (\r@(st, _) -> case e r of
              AE ee x -> withEff ee $ withEff EVW $ push (stDyn st) x >> k r)
          3 -> pure (\r@(st, _) -> withEff EVW (push0 (stDyn st) >> pop (stDyn st)) >> k r)
          4 -> do
            e <- expr WI8
            pure (\r@(st, _) -> case e r of
              AE ee x -> withEff ee $ withEff EVW $ ((stPt st).y .= x) >> k r)
          5 -> pure (\r@(st, _) -> withEff EVW (delete (stPt st) >> delete (stVars st WU256)) >> k r)
          _ -> do
            i <- expr WU256
            e <- expr WU8
            pure (\r@(st, _) -> case (i r, e r) of
              (AE ei y, AE ee x) -> j2 ei ECW (\e0 -> j2 EVW e0 (\e1 -> j2 e1 EVW (\e2 ->
                withEff e2 $ withEff ee $ (stArr st ! (y % 3) .= x) >> k r))))
    ifS = do
      c <- expr WBool
      a <- nestedS lpw ukw senv
      b <- nestedS lpw ukw senv
      useElse <- bool
      k <- rest senv
      pure (\r -> case c r of
        AE ec x -> withEff ec $ do
          if useElse then ifElse x (a r) (b r) else ifThen x (a r)
          k r)
    whileS = do
      c <- expr WBool
      body <- nestedS TrueW ukw senv
      k <- rest senv
      pure (\r -> case c r of
        AE ec x -> withEff ec $ while x (body r) >> k r)
    breakS = case lpw of
      TrueW -> do
        k <- rest senv
        isBreak <- bool
        pure (\r -> (if isBreak then break_ else continue_) >> k r)
      FalseW -> discard
    uncheckedS = case ukw of
      FalseW -> do
        body <- nestedS lpw TrueW senv
        k <- rest senv
        pure (\r -> unchecked (body r) >> k r)
      TrueW -> discard
    requireS = do
      c <- expr WBool
      withMsg <- bool
      k <- rest senv
      pure (\r -> case c r of
        AE ec x -> withEff ec $ (if withMsg then require x "falhou" else assert x) >> k r)
    revertS = do
      e <- expr WU256
      k <- rest senv
      pure (\r@(st, _) -> case e r of
        AE ee x -> withEff ee $ ifThen false (revertWith (stErr st) x >> revert "nunca") >> k r)
    retS = do
      k <- rest senv
      case rw of
        NoRet -> pure (\r -> ifThen true ret_ >> k r)
        OneRet w -> case vd w of
          VD -> do
            e <- expr w
            pure (\r -> case e r of AE ee x -> withEff ee $ ifThen true (ret x) >> k r)
    emitS = case isMut p of
      Nothing -> discard
      Just Refl -> do
        a <- expr WAddr
        e <- expr WU256
        k <- rest senv
        pure (\r@(st, _) -> case (a r, e r) of
          (AE ea xa, AE ee xe) -> j2 ea ee (\ej -> withEff ej $ emit (stEv st) (xa, xe) >> k r))
    memS = do
      x <- expr WU256
      y <- expr WI8
      k <- rest senv
      pure (\r -> case (x r, y r) of
        (AE ex ux, AE ey uy) -> j2 ey ECW (\e1 -> j2 ex e1 (\e2 -> j2 EPW e2 (\es -> withEff es $ withEff EPW $ do
          pt <- local "pt" (struct @Point (ux, uy, lit (BytesN 0xdeadbeef), enumLit Blue))
          pt.x += 1
          xs <- local "xs" (new @UInt256 (u256 3))
          xs ! 1 .= pt.x
          k r))))
    lowS = case isMut p of
      Nothing -> discard
      Just Refl -> do
        a <- expr WAddr
        k <- rest senv
        pure (\r -> case a r of
          AE ea xa -> withEff ea $ withEff EPW $ do
            ok <- lowCallAs "ok" xa (WithValue 0)
            lowCallInto ok xa NoValue
            lowCall_ xa NoValue
            k r)
    callS = case isMut p of
      Nothing -> discard
      Just Refl -> do
        FnSig i pw rw' m <- elements fns
        case (vd pw, vd rw') of
          (VD, VD) -> do
            a <- expr pw
            k <- rest (SomeTy rw' : senv)
            pure (\r@(st, env) -> case a r of
              AE ea x -> withEff ea $ withMutC m $ do
                let f = fnAt st i pw rw' m
                call_ f x
                v <- callAs "c" f x
                k (st, SomeLocal rw' v : env))
    tryS = case isMut p of
      Nothing -> discard
      Just Refl -> do
        FnSig i pw rw' m <- elements fns
        case (vd pw, vd rw') of
          (VD, VD) -> do
            a <- expr pw
            body <- genStmts p rw lpw ukw fns (SomeTy rw' : senv) (n `div` 2)
            k <- rest senv
            withPanic <- bool
            pure (\r@(st, env) -> case a r of
              AE ea x -> withEff ea $ withEff EVW $ withMutC m $ do
                try_ this (fnAt st i pw rw' m) x (\res -> body (st, SomeLocal rw' res : env))
                  (if withPanic then catchPanic (\_ -> pure ()) <> catchAll (pure ())
                   else catchError (pure ()))
                k r)

    -- Tuplas (F13b): desestruturação de uma chamada interna com dois retornos,
    -- troca de duas locais do mesmo tipo e atribuição de retornos a variáveis de
    -- estado, com componentes omitidos.
    tupDeclS = do
      x <- expr WU256
      y <- expr WI8
      k <- rest (SomeTy WI8 : SomeTy WU256 : senv)
      pure (\r@(st, env) -> case (x r, y r) of
        (AE ex ux, AE ey uy) -> j2 ex ey (\ej -> withEff ej $ withPureC p $ do
          (a, b) <- callTup ["ta", "tb"] (stPair st) (ux, uy)
          k (st, SomeLocal WI8 b : SomeLocal WU256 a : env)))
    sameTyPairs = [(i, j', st') | (i, st'@(SomeTy w)) <- zip [0 :: Int ..] senv
                                , (j', SomeTy w') <- zip [0 :: Int ..] senv, i P.< j', sameTy w w']
    tupSwapS = do
      (i, j', SomeTy w) <- elements sameTyPairs
      case vd w of
        VD -> do
          k <- rest senv
          pure (\r -> withEff EPW $ do
            let a = local' r i w
                b = local' r j' w
            assignTup (a, b) (tupleOf (b, a))
            k r)
    tupAssignCallS = case isMut p of
      Nothing -> discard
      Just Refl -> do
        x <- expr WU256
        y <- expr WI8
        which <- choose (0 :: Int, 2)
        external <- bool
        k <- rest senv
        pure (\r@(st, _) -> case (x r, y r) of
          (AE ex ux, AE ey uy) -> j2 ex ey (\ej -> withEff ej $ withEff EVW $ do
            let src = if external then fromExt this (stPairExt st) (ux, uy) else fromCall (stPair st) (ux, uy)
            case which of
              0 -> assignTup (stVars st WU256, stVars st WI8) src
              1 -> assignTup (stVars st WU256, Skip) src
              _ -> assignTup (Skip, stVars st WI8) src
            k r))

localOf :: (SolType t, Decl0Ok t) => TyW t -> String -> Code s (Exp (CtrS s) PureE 'LLocal t)
localOf _ = local0

-- * Programas

-- | Uma função gerada: nome, parâmetro, retorno, mutabilidade, modificadores
-- e corpo.
data FunPlan where
  FunPlan :: String -> TyW p -> RetW rs -> MutW m -> Bool -> Bool
          -> (R -> Code (Sx (PermOf m) rs 'False 'False) ()) -> FunPlan
  -- | @fallback() external@ (não @payable@), executado por chamadas de baixo
  -- nível com dados vazios e por envios sem valor.
  FallbackPlan :: (R -> Code (Sx 'PMut '[] 'False 'False) ()) -> FunPlan

permOf :: MutW m -> PermW (PermOf m)
permOf m = case mutD m of MutD _ pw -> pw

genPlans :: Gen [FunPlan]
genPlans = do
  n <- choose (1 :: Int, 6)
  go 0 [] n
  where
    go :: Int -> [FnSig] -> Int -> Gen [FunPlan]
    go _ fns 0 = do
      withFallback <- bool
      size <- choose (1 :: Int, 6)
      if withFallback
        then (\b -> [FallbackPlan b]) <$> genStmts PMutW NoRet FalseW FalseW fns [] size
        else pure []
    go i fns k = do
      SomeTy pw <- elements allTys
      someM <- elements [SomeMut MWPure, SomeMut MWView, SomeMut MWNon]
      withRet <- frequency [(1, pure False), (3, pure True)]
      SomeTy rw <- elements allTys
      nz <- bool
      ns <- bool
      size <- choose (1 :: Int, 10)
      let name = "f" <> show (length fns) <> "_" <> show i
      case someM of
        SomeMut m -> case vd pw of
          VD -> if withRet
            then case vd rw of
              VD -> do
                body <- genStmts (permOf m) (OneRet rw) FalseW FalseW fns [SomeTy pw, SomeTy rw] size
                final <- genExp (permOf m) fns [SomeTy pw, SomeTy rw] rw 4
                let full r = body r >> retWith (permOf m) (final r)
                rest <- go (i P.+ 1) (fns <> [FnSig (length fns) pw rw m]) (k P.- 1)
                pure (FunPlan name pw (OneRet rw) m nz ns full : rest)
            else do
              body <- genStmts (permOf m) NoRet FalseW FalseW fns [SomeTy pw] size
              rest <- go (i P.+ 1) fns (k P.- 1)
              pure (FunPlan name pw NoRet m nz ns body : rest)

-- | @return e@ ao fim do corpo.
retWith :: forall p r. PermW p -> AE r -> Code (Sx p '[r] 'False 'False) ()
retWith p (AE ef x) = case effOk @'[r] @'False @'False ef p of
  Just Dict -> ret x
  Nothing -> error "gerador: retorno fora do contexto"

data SomeMut where
  SomeMut :: MutW m -> SomeMut

-- | A permissão de uma função @view@ ou que altera o estado admite @notSelf@.
viewMut :: MutW m -> Maybe (PermLe 'PView (PermOf m) :~: 'True)
viewMut = \case
  MWView -> Just Refl
  MWNon -> Just Refl
  MWPure -> Nothing

defineFn :: St -> FunPlan -> ContractM G (Maybe SomeFn)
defineFn st (FallbackPlan body) = fallback nonpayable (body (st, [])) >> pure Nothing
defineFn st (FunPlan name pw rw m useNz useNs body) = case (mutD m, vd pw) of
  (MutD ms _, VD) -> case rw of
    NoRet -> do
      _ <- fn public ms name (argOf pw "a") () $ \a () ->
        withMods (modsFor st m pw useNz useNs a) (body (st, [SomeLocal pw a]))
      pure Nothing
    OneRet rt -> case vd rt of
      VD -> do
        f <- fn public ms name (argOf pw "a") (argOf rt "r") $ \a v ->
          withMods (modsFor st m pw useNz useNs a) (body (st, [SomeLocal pw a, SomeLocal rt v]))
        pure (Just (SomeFn pw rt m f))
  where
    argOf :: TyW t -> String -> Arg t
    argOf _ = arg

-- | Os modificadores de uma função gerada: @nonzero(a)@ se o parâmetro é
-- @uint256@, @notSelf@ se a função é @view@ ou altera o estado.
modsFor :: forall m p rs. PermLe 'PPure (PermOf m) ~ 'True
        => St -> MutW m -> TyW p -> Bool -> Bool -> Exp G PureE 'LLocal p
        -> [ModUse (Sx (PermOf m) rs 'False 'False)]
modsFor st m pw useNz useNs a = nz <> ns
  where
    nz = case eqTy pw WU256 of
      Just Refl | useNz -> [use (stNonzero st) a]
      _ -> []
    ns = case viewMut m of
      Just Refl | useNs -> [use (stNotSelf st) ()]
      _ -> []

buildContract :: [FunPlan] -> ContractDef G ()
buildContract plans = contract $ mdo
  vBool <- stateVar @Bool public "sBool"
  vU8 <- stateVar @UInt8 public "sU8"
  vU256 <- stateVar @UInt256 public "sU256"
  vI8 <- stateVar @Int8 internal "sI8"
  vI256 <- stateVar @Int256 public "sI256"
  vB1 <- stateVar @Bytes1 public "sB1"
  vB4 <- stateVar @Bytes4 private "sB4"
  vB20 <- stateVar @Bytes20 public "sB20"
  vB32 <- stateVar @Bytes32 internal "sB32"
  vAddr <- stateVarInit @Address public "sAddr" sender
  vColor <- stateVar @(EnumOf Color) public "sColor"
  mp <- stateVar @(Mapping Address UInt256) public "sMap"
  arr <- stateVar @(Array UInt8 3) public "sArr"
  dyn <- stateVar @(DArray UInt256) public "sDyn"
  pt <- stateVar @(Struct Point) public "sPt"
  pts <- stateVar @(Mapping UInt256 (Struct Point)) public "sPts"
  cu <- constant @UInt256 internal "CU" 12345
  ci <- constant @Int8 public "CI" (-7)
  cdiv <- constant @UInt256 internal "CDIV" (cu / 7)
  ev <- event @'[Indexed Address, UInt256] "Ev"
  let er = fileError @'[UInt256] "Er"
  nz <- modifier pureFn "nonzero" (arg @UInt256 "v") $ \v -> before (require (v /= 0) "zero")
  ns <- modifier view "notSelf" () $ \() -> before (require (sender /= self) "self")
  let vars :: forall t. TyW t -> Exp G ViewE 'LStore t
      vars = \case
        WBool -> vBool
        WU8 -> vU8
        WU256 -> vU256
        WI8 -> vI8
        WI256 -> vI256
        WB1 -> vB1
        WB4 -> vB4
        WB20 -> vB20
        WB32 -> vB32
        WAddr -> vAddr
        WColor -> vColor
      st = St vars mp arr dyn pt pts cu ci cdiv ev er nz ns (catMaybes fns) pairFn pairExtFn
  pairFn <- fn internal pureFn "pair" (arg @UInt256 "x", arg @Int8 "y") (arg @UInt256 "a", arg @Int8 "b") $
    \(x, y) (a, b) -> do
      assignTup (a, b) (tupleOf (x, y))
      ifThen (a > 100) $ rets (a - 1, b)
      rets (a, neg b)
  pairExtFn <- fn public view "pairExt" (arg @UInt256 "x", arg @Int8 "y") (arg @UInt256 "a", arg @Int8 "b") $
    \(x, y) _ -> do
      (c, d) <- callTup ["c", "d"] pairFn (x, y)
      rets (c + vU256, d)
  fns <- mapM (defineFn st) plans
  pure ()

-- | O número de comandos (inclusive os aninhados) do programa montado.
stmtCount :: Sprogram -> Int
stmtCount = length . filter ("Ss" `isPrefixOf`) . tails . show

bucket :: Int -> String
bucket n
  | n P.< 10 = "< 10"
  | n P.< 30 = "10-29"
  | n P.< 60 = "30-59"
  | otherwise = ">= 60"

-- | Um programa gerado, montado (com os erros residuais da montagem).
genProgram :: Gen (Either String Sprogram)
genProgram = (\plans -> program [anyContract (buildContract plans)]) <$> genPlans
