module Main (main) where

import qualified Data.Map.Strict as Map
import SolPbt.Core.Examples
import SolPbt.Core.Interp
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck

main :: IO ()
main = defaultMain $ testGroup "solpbt-core (F3: interpretador e type checker extraídos)"
  [ testGroup "type checker" typecheckTests
  , testGroup "MyTokenM1" tokenTests
  , testGroup "fuel" fuelTests
  , testGroup "realizadores (ExtrSolPbt.v)" realizerTests
  ]

-- * Contas e transações

alice, bob, token :: Integer
alice = 0xA11CE
bob = 0xB0B
token = 0x70CE

blk :: Block
blk = MkBlock 1700000000 1 0

fuel :: Integer
fuel = 100000

prog :: Program
prog = [myTokenM1]

run :: State -> Tx -> (Tx_result, State)
run sg t = case interpTx fuel prog sg t of
  Ok r -> r
  other -> error ("transação não terminou: " <> show (fmap fst other))

call :: State -> Integer -> String -> [Value] -> (Tx_result, State)
call sg from f args = run sg (TxCall from token f args blk)

deployed :: State
deployed = case run emptyState (TxDeploy alice token "MyTokenM1" [VInt 100] blk) of
  (TxSuccess [], sg) -> sg
  (r, _) -> error ("implantação falhou: " <> show r)

balance :: State -> Integer -> Maybe Value
balance sg a = getter prog sg token "balanceOf" [VInt a]

totalSupply :: State -> Maybe Value
totalSupply sg = getter prog sg token "totalSupply" []

-- | Estados comparados pelo que os getters observam.
observe :: State -> [Maybe Value]
observe sg =
  [totalSupply sg, balance sg alice, balance sg bob
  , getter prog sg token "allowance" [VInt alice, VInt bob]]

uintMax :: Integer
uintMax = 2 ^ (256 :: Int) - 1

tokenTests :: [TestTree]
tokenTests =
  [ testCase "implantação: totalSupply e saldo do criador" $ do
      totalSupply deployed @?= Just (VInt 100)
      balance deployed alice @?= Just (VInt 100)
      getter prog deployed token "minter" [] @?= Just (VInt alice)
      assertBool "conta tem código" (hasCode deployed token)
  , testCase "transfer(bob, 30)" $ do
      let (r, sg) = call deployed alice "transfer" [VInt bob, VInt 30]
      r @?= TxSuccess [VBool True]
      balance sg alice @?= Just (VInt 70)
      balance sg bob @?= Just (VInt 30)
      totalSupply sg @?= Just (VInt 100)
  , testCase "transfer acima do saldo reverte e não altera o estado (T5)" $ do
      let (r, sg) = call deployed alice "transfer" [VInt bob, VInt 101]
      r @?= TxReverted (RError "insufficient balance")
      observe sg @?= observe deployed
  , testCase "approve + transferFrom" $ do
      let (r1, sg1) = call deployed alice "approve" [VInt bob, VInt 50]
      r1 @?= TxSuccess [VBool True]
      getter prog sg1 token "allowance" [VInt alice, VInt bob] @?= Just (VInt 50)
      let (r2, sg2) = call sg1 bob "transferFrom" [VInt alice, VInt bob, VInt 20]
      r2 @?= TxSuccess [VBool True]
      balance sg2 bob @?= Just (VInt 20)
      getter prog sg2 token "allowance" [VInt alice, VInt bob] @?= Just (VInt 30)
      let (r3, _) = call sg2 bob "transferFrom" [VInt alice, VInt bob, VInt 31]
      r3 @?= TxReverted (RError "insufficient allowance")
  , testCase "mint por quem não é o minter reverte" $
      fst (call deployed bob "mint" [VInt bob, VInt 1]) @?= TxReverted (RError "not minter")
  , testCase "mint que estoura totalSupply: Panic(0x11)" $ do
      let (r, sg) = call deployed alice "mint" [VInt bob, VInt uintMax]
      r @?= TxReverted (RPanic 0x11)
      observe sg @?= observe deployed
  , testCase "função internal não é chamável por transação" $
      fst (call deployed alice "_mint" [VInt alice, VInt 1]) @?= TxReverted RNone
  , testCase "argumento fora da faixa do parâmetro reverte sem dados" $
      fst (call deployed alice "transfer" [VInt bob, VInt (uintMax + 1)]) @?= TxReverted RNone
  , testCase "remetente com código: transação inválida" $
      fst (call deployed token "transfer" [VInt bob, VInt 1]) @?= TxInvalid
  , testCase "destino sem código: sucesso sem efeito" $
      fst (run deployed (TxCall alice bob "transfer" [] blk)) @?= TxSuccess []
  , testCase "implantar duas vezes no mesmo endereço é inválido" $
      fst (run deployed (TxDeploy alice token "MyTokenM1" [VInt 1] blk)) @?= TxInvalid
  , testProperty "invariante: soma dos saldos = totalSupply" $
      forAll (listOf genOp) $ \ops ->
        let final = foldl step deployed ops
            supply = sum [n | Just (VInt n) <- map (balance final) holders]
        in totalSupply final === Just (VInt supply)
  ]
  where
    holders = [alice, bob, 0xC0FFEE]
    genOp = do
      from <- elements holders
      to <- elements holders
      v <- frequency [(4, choose (0, 120)), (1, pure uintMax)]
      f <- elements ["transfer", "mint", "approve", "transferFrom"]
      args <- case f of
        "transferFrom" -> do
          owner <- elements holders
          pure [VInt owner, VInt to, VInt v]
        _ -> pure [VInt to, VInt v]
      pure (from, f, args)
    step sg (from, f, args) = snd (call sg from f args)

-- * Type checker

typecheckTests :: [TestTree]
typecheckTests =
  [ testCase "MyTokenM1 é bem tipado" $ typecheck [myTokenM1] @?= True
  , testCase "função view que escreve no storage é rejeitada" $
      typecheck [withFun (MkFun "f" [] [] Public View
        [SAssign (EState "totalSupply") (ELit uint256 (VInt 1))])] @?= False
  , testCase "return sem valor numa função com retorno é rejeitado" $
      typecheck [withFun (MkFun "f" [] [("r", uint256)] Public Nonpayable
        [SReturn Nothing])] @?= False
  , testCase "R-SIMPLE-TARGET: m[k] = f() com f mutável é rejeitado" $
      typecheck [withFun (MkFun "f" [] [] Public Nonpayable
        [SAssign (EIndex (EState "balanceOf") (ELit TAddress (VInt 1)))
                 (ECall "g" [])])
        `withExtra` MkFun "g" [] [("r", uint256)] Internal Nonpayable []] @?= False
  , testCase "declaração como corpo de if é rejeitada" $
      typecheck [withFun (MkFun "f" [] [] Public Pure
        [SIf (ELit TBool (VBool True)) (SDecl uint256 "x" Nothing) (SBlock [])])] @?= False
  , testCase "literal fora da faixa é rejeitado" $
      typecheck [withFun (MkFun "f" [] [("r", uint256)] Public Pure
        [SReturn (Just (ELit uint256 (VInt (uintMax + 1))))])] @?= False
  ]
  where
    withFun fd = case myTokenM1 of
      MkContract n vs fs c -> MkContract n vs (fs ++ [fd]) c
    withExtra (MkContract n vs fs c) fd = MkContract n vs (fs ++ [fd]) c

-- * Fuel

fuelTests :: [TestTree]
fuelTests =
  [ testCase "laço infinito termina em OutOfFuel, distinto de revert" $ do
      let loopC = MkContract "Loop" []
            [MkFun "spin" [] [] Public Pure
              [SWhile (ELit TBool (VBool True)) (SBlock [])]] Nothing
          p = [loopC]
      typecheck p @?= True
      let sg = case interpTx 100 p emptyState (TxDeploy alice 1 "Loop" [] blk) of
            Ok (TxSuccess [], s) -> s
            _ -> error "implantação"
      case interpTx 1000 p sg (TxCall alice 1 "spin" [] blk) of
        OutOfFuel -> pure ()
        other -> assertFailure ("esperado OutOfFuel: " <> show (fmap fst other))
  ]

-- * Realizadores

-- | Referência para [Z.quot]/[Z.rem] do Stdlib, escrita a partir da
-- especificação (truncamento em direção a zero; divisor zero dá 0 e x).
refQuot, refRem :: Integer -> Integer -> Integer
refQuot _ 0 = 0
refQuot a b = signum a * signum b * (abs a `div` abs b)
refRem a 0 = a
refRem a b = a - b * refQuot a b

realizerTests :: [TestTree]
realizerTests =
  [ testProperty "Z.quot" $ \a b -> zQuot a b === refQuot a b
  , testProperty "Z.rem" $ \a b -> zRem a b === refRem a b
  , testProperty "Data.Map: get após set (mesma chave)" $
      \(m :: [(Integer, Int)]) k v -> Map.lookup k (Map.insert k v (Map.fromList m)) === Just v
  , testProperty "Data.Map: get após set (outra chave)" $
      \(m :: [(Integer, Int)]) k k' v -> k /= k' ==>
        Map.lookup k' (Map.insert k v (Map.fromList m)) === Map.lookup k' (Map.fromList m)
  , testProperty "Data.Map: intersection realiza SMap.restrict" $
      \(m :: [(String, Int)]) (d :: [(String, Bool)]) k ->
        let mm = Map.fromList m; dd = Map.fromList d
        in Map.lookup k (Map.intersection mm dd)
             === (if Map.member k dd then Map.lookup k mm else Nothing)
  , testProperty "divisão checked em uint8 (Values.eval_binop)" $
      forAll (choose (0, 255)) $ \a -> forAll (choose (0, 255)) $ \b ->
        evalBinop BDiv (TUint 8) Chk (VInt a) (VInt b)
          === Just (if b == 0 then XRev (RPanic 0x12) else XOk (VInt (a `quot` b)))
  , testProperty "soma checked e unchecked em uint8" $
      forAll (choose (0, 255)) $ \a -> forAll (choose (0, 255)) $ \b ->
        evalBinop BAdd (TUint 8) Chk (VInt a) (VInt b)
          === Just (if a + b <= 255 then XOk (VInt (a + b)) else XRev (RPanic 0x11))
        .&&. evalBinop BAdd (TUint 8) Wrap (VInt a) (VInt b)
          === Just (XOk (VInt ((a + b) `mod` 256)))
  ]
