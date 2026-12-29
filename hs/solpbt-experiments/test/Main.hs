{-# LANGUAGE OverloadedStrings #-}

-- | Testes do mutador e do harness da F11c (ADR 0029).
module Main (main) where

import Data.List (isInfixOf, nub)
import qualified Data.Text as T
import SolPbt.Core.Interp (Scontract (..), contractsOf, programOf)
import SolPbt.Core.World (newWorldFromSource)
import SolPbt.Experiments
import SolPbt.Experiments.Harness
import SolPbt.Experiments.Mutate
import SolPbt.PBT.Deploy
import SolPbt.Syntax (parseProgram, renderProgram)
import Test.Tasty
import Test.Tasty.HUnit

source :: T.Text
source = T.unlines
  [ "// SPDX-License-Identifier: MIT"
  , "pragma solidity ^0.8.27;"
  , "interface IVault {"
  , "    function deposit() external payable;"
  , "    function withdraw(uint256 amount) external;"
  , "    function balances(address a) external view returns (uint256);"
  , "}"
  , "contract Vault {"
  , "    uint256 public constant LIMIT = 100 ether;"
  , "    mapping(address => uint256) public balances;"
  , "    uint256 public total;"
  , "    function deposit() external payable {"
  , "        require(msg.value <= LIMIT, \"limit\");"
  , "        balances[msg.sender] += msg.value;"
  , "        total += msg.value;"
  , "    }"
  , "    function withdraw(uint256 amount) external {"
  , "        if (balances[msg.sender] < amount) revert();"
  , "        balances[msg.sender] -= amount;"
  , "        total -= amount;"
  , "        (bool ok, ) = msg.sender.call{value: amount}(\"\");"
  , "        require(ok && true);"
  , "    }"
  , "}"
  , "contract VaultTest {"
  , "    IVault public immutable vault;"
  , "    constructor(IVault v) { vault = v; }"
  , "    function invariant_solvent() public view returns (bool) {"
  , "        return address(vault).balance >= vault.balances(address(uint160(0x10000)));"
  , "    }"
  , "    function poke(uint256 x) public pure { assert(x != 7); }"
  , "}"
  ]

main :: IO ()
main = defaultMain $ case parseProgram "Vault.sol" source of
  Left _ -> testCase "parse" (assertFailure "o programa de teste não foi lido")
  Right sp -> testGroup "solpbt-experiments"
    [ testGroup "mutantes"
        [ testCase "todos os operadores aparecem" $ do
            let ms = concat [contractMutants k | k@(MkSContract "Vault" _ _ _ _ _ _ _ _ _ _ _) <- contractsOf sp]
                ops = nub (map mOperator ms)
            mapM_ (\o -> assertBool ("operador " <> o) (o `elem` ops)) ["AOR", "ROR", "LOR", "NEG", "SDL", "LIT"]
        , testCase "válidos: elaborados, distintos, só no alvo" $ do
            let (valid, _) = validMutants sp "Vault"
                texts = map (renderProgram . snd) valid
            assertBool "há mutantes" (length valid > 20)
            assertEqual "distintos" (length texts) (length (nub texts))
            assertBool "diferentes do original" (renderProgram sp `notElem` texts)
            mapM_ (\(_, p) -> assertBool "elaborado" (either (const False) (const True) (newWorldFromSource p))) valid
            mapM_ (\(_, p) -> assertEqual "VaultTest intacto" (keep "VaultTest" sp) (keep "VaultTest" p)) valid
        , testCase "diferença: as linhas trocadas" $ do
            let (valid, _) = validMutants sp "Vault"
                diffs = [mutantDiff sp p | (_, p) <- valid]
            assertBool "toda diferença tem linhas" (all (\(a, b) -> not (null a && null b)) diffs)
            assertBool "um require negado"
              (any (\(a, b) -> a == ["require(msg.value <= LIMIT, \"limit\");"]
                               && b == ["require(!(msg.value <= LIMIT), \"limit\");"]) diffs)
        ]
    , testGroup "harness"
        [ testCase "a campanha vira harness com wrappers e invariantes" $
            case autoCampaigns defaultDeployConfig sp of
              Right [ac] -> case prepareCampaign (HarnessConfig 1000 30) defaultDeployConfig sp ac of
                Left e -> assertFailure e
                Right p -> do
                  let file f = maybe "" id (lookup f (pFiles p))
                      h = file "Harness.sol"
                  assertEqual "campanha" "VaultTest[IVault=Vault]" (pCampaign p)
                  assertBool "implanta com prank" ("vm.prank(address(uint160(0x10000)));" `isInfixOf` h)
                  assertBool "repassa deposit com valor" ("function vault_deposit() public payable" `isInfixOf` h)
                  assertBool "repassa poke" ("function vaultTest_poke(uint256 p0) public" `isInfixOf` h)
                  assertBool "atacante" ("new BoitataAttacker(" `isInfixOf` h)
                  assertBool "invariante" ("function invariant_VaultTest_solvent()" `isInfixOf` h)
                  assertBool "Foundry junta as invariantes"
                    ("harness.invariant_VaultTest_solvent()" `isInfixOf` file "test/Solpbt.t.sol")
                  assertBool "Echidna com um worker" ("workers: 1" `isInfixOf` file "echidna.yaml")
                  assertBool "Tools.sol tem o atacante" ("contract BoitataAttacker" `isInfixOf` file "Tools.sol")
              Right acs -> assertFailure ("campanhas: " <> show (length acs))
              Left e -> assertFailure e
        ]
    ]
  where
    keep n p = [renderProgram (programOf [k]) | k@(MkSContract m _ _ _ _ _ _ _ _ _ _ _) <- contractsOf p, m == n]
