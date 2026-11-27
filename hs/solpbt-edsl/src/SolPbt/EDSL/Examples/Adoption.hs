-- | @examples/AdoptionM1.sol@ na EDSL.
module SolPbt.EDSL.Examples.Adoption (AdoptionM1, adoptionM1) where

import Prelude hiding ((&&), (*), (**), (+), (-), (/), (/=), (<), (<=), (==), (>), (>=), (||), not)

import SolPbt.EDSL

data AdoptionM1

adoptionM1 :: ContractDef AdoptionM1 ()
adoptionM1 = contract $ do
  adopters <- stateVar @(Mapping UInt256 Address) public "adopters"
  _ <- fn public nonpayable "adopt" (arg "petId") (arg @UInt256 "id") $ \petId _ -> do
    require (petId <= 15) "invalid pet"
    adopters ! petId .= sender
    ret petId
  pure ()
