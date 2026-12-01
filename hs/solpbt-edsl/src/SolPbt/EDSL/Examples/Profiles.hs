{-# LANGUAGE OverloadedRecordDot #-}
{-# LANGUAGE OverloadedStrings #-}

-- | @examples/Profiles.sol@ na EDSL (F13a, ADR 0031): strings em variáveis de
-- estado, campos de struct, elementos de array e chaves de mapeamento, um
-- evento com @string indexed@, um erro com @string@, mensagens de @require@ e
-- @revert@ vindas de variáveis e @catch Error(string memory why)@.
module SolPbt.EDSL.Examples.Profiles
  ( Profiles
  , Prober
  , Profile
  , ProfilesH (..)
  , profiles
  , prober
  , profilesProgram
  ) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import SolPbt.EDSL

data Profiles
data Prober
data Profile

instance SolStruct Profile where
  type Fields Profile = '[ "name" ::: Str, "bio" ::: Str, "updates" ::: UInt32 ]

-- | A função de @Profiles@ que o @Prober@ chama.
newtype ProfilesH = ProfilesH {pFail :: Fn Profiles '[Str] '[] 'VPublic 'MPure}

profiles :: ContractDef Profiles ProfilesH
profiles = contract $ do
  registered <- event @'[Indexed Address, Indexed Str, Str] "Registered"
  nameTaken <- customError @'[Str, Address] "NameTaken"
  _ <- constant @Str public "VERSION" "profiles-1"
  lastName <- stateVar @Str public "lastName"
  profs <- stateVar @(Mapping Address (Struct Profile)) public "profiles"
  ownerOf <- stateVar @(Mapping Str Address) public "ownerOf"
  names <- stateVar @(DArray Str) public "names"
  let mine = profs ! sender
  _ <- fn public nonpayable "register" (arg @Str "name", arg @Str "bio") () $ \(name, bio) () -> do
    current <- local "current" (ownerOf ! name)
    ifThen (current /= 0) $ revertWith nameTaken (name, current)
    ownerOf ! mine.name .= 0
    mine .= struct @Profile (name, bio, mine.updates + 1)
    ownerOf ! name .= sender
    push names name
    lastName .= name
    emit registered (sender, name, bio)
  _ <- fn public nonpayable "clear" () () $ \() () -> do
    ownerOf ! mine.name .= 0
    delete mine
  _ <- fn public view "nameOf" (arg @Address "who") (arg @Str "r") $ \who _ -> ret (profs ! who).name
  _ <- fn public view "count" () (arg @UInt256 "r") $ \() _ -> ret (len names)
  _ <- fn public view "check" (arg @Address "who", arg @Str "reason") () $ \(who, reason) () ->
    requireS (ownerOf ! (profs ! who).name == who) reason
  failFn <- fn public pureFn "fail" (arg @Str "reason") () $ \reason () -> revertS reason
  pure (ProfilesH failFn)

prober :: ContractDef Prober ()
prober = contract $ do
  let ProfilesH failFn = handles profiles
  target <- stateVar @(Contract Profiles) public "target"
  lastError <- stateVar @Str public "lastError"
  _ <- fn public nonpayable "probe" (arg @Str "reason") () $ \reason () ->
    try_ target failFn reason (\() -> lastError .= "") (catchErrorAs (\why -> lastError .= why))
  ctor (arg "t") $ \t -> target .= t

profilesProgram :: [AnyContract]
profilesProgram = [anyContract profiles, anyContract prober]
