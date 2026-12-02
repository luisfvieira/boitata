-- | Um programa escrito direto na forma concreta, com o que os exemplos da
-- EDSL não têm: @receive@ e @fallback@, as três formas da chamada de baixo
-- nível, @try@ com todas as cláusulas, o @else@ pendente, corpos sem bloco,
-- escapes em strings, ponteiros de storage, arrays em memória, @unchecked@,
-- @while@ com @break@ e @continue@, constantes, precedência e @string@
-- (variáveis, chave de mapeamento, literal em @bytesM@, mensagem e
-- @catch Error@ com nome, ADR 0031) e tuplas (desestruturação de chamadas
-- internas e externas e de tuplas, componentes omitidos e @return@ de tupla,
-- ADR 0032) e declarações de nível de arquivo e nomes qualificados (structs,
-- enums, eventos e erros de arquivo e de interface, @D.T@, @D.E.V@, @D.S(...)@,
-- @emit D.E@, @revert D.E@, @require(c, D.E(...))@, @type(D.E).max@, ADR 0033).
-- O golden é
-- @test/golden/Showcase.sol@; o programa passa na elaboração extraída.
module Showcase (showcase) where

import SolPbt.Core.Interp

u256, u8 :: Sty
u256 = SyUint 256
u8 = SyUint 8

n :: Integer -> Sexpr
n = SxNum

v :: String -> Sexpr
v = SxName

bin :: Binop -> Sexpr -> Sexpr -> Sexpr
bin = SxBin

set :: String -> Sexpr -> Sstmt
set x = SsAssign (v x)

fun :: String -> [(String, Sty)] -> [(String, Sty)] -> Visibility -> Mutability -> [Sstmt] -> Sfun_decl
fun f ps rs vis mu ss = MkSFun f ps rs vis mu ss []

runner :: Scontract
runner = MkSContract "IRunner"
  [MkSStruct "Job" [("kind", SyNamed "Kind"), ("n", u256)]]
  [MkSEnum "Kind" ["Slow", "Fast"]]
  []
  [ fun "run" [("v", u256)] [("out", u256)] External Payable []
  , fun "pair" [] [("", u256), ("", SyBool)] External View []
  , fun "job" [] [("", SyMem (SyNamed "Job"))] External View [] ]
  Nothing [MkSEvent "Ran" [(u256, False)]] [MkSError "Busy" [u256]] [] True Nothing Nothing

showcaseC :: Scontract
showcaseC = MkSContract "Showcase"
  [MkSStruct "Pair" [("a", u256), ("b", SyBool)]]
  [MkSEnum "Mode" ["Off", "On"]]
  [ MkSVar "LIMIT" u256 Public (Just (n 10)) VkConst
  , MkSVar "owner" SyAddress Public Nothing VkImmut
  , MkSVar "pair" (SyNamed "Pair") Internal Nothing VkVar
  , MkSVar "items" (SyDArray u256) Public Nothing VkVar
  , MkSVar "credit" (SyMapping SyAddress u256) Private Nothing VkVar
  , MkSVar "mode" (SyNamed "Mode") Public Nothing VkVar
  , MkSVar "tag" (SyBytes 4) Public (Just (SxHex 0x0a 8)) VkVar
  , MkSVar "NAME" SyString Public (Just (SxStr "show")) VkConst
  , MkSVar "label" SyString Public (Just (SxStr "caf\xc3\xa9")) VkVar
  , MkSVar "byName" (SyMapping SyString u256) Public Nothing VkVar
  ]
  [ fun "precedence" [("x", u256), ("y", u256)] [("r", u256)] Public Pure
      [ set "r" (bin BMul (bin BAdd (v "x") (v "y")) (bin BExp (n 2) (bin BExp (n 3) (n 1))))
      , set "r" (bin BSub (v "r") (bin BSub (v "x") (v "y")))
      , set "r" (bin BShl (bin BAdd (v "r") (n 1)) (n 2))
      , set "r" (bin BBitOr (v "r") (bin BBitXor (v "x") (bin BBitAnd (v "y") (n 7))))
      , SsDecl SyBool "c" (Just (SxOr (bin BEq (bin BBitAnd (v "r") (n 1)) (n 0))
          (SxAnd (bin BLt (v "x") (v "y")) (SxUn UNot (bin BGe (v "y") (n 3))))))
      , set "r" (SxCond (v "c") (v "x") (SxCond (SxAnd (v "c") (v "c")) (v "y") (n 0)))
      , SsDecl (SyInt 256) "s" (Just (SxUn UNeg (SxUn UNeg (SxConv (SyInt 256) (v "x")))))
      , set "s" (bin BExp (SxUn UNeg (v "s")) (n 2))
      , set "r" (bin BAdd (v "r") (SxIndex (SxNew u256 (n 3)) (n 0)))
      , set "r" (bin BAdd (v "r") (SxConv u256 (SxMax u8)))
      ]
  , fun "branches" [("x", u256)] [("r", u256)] Public Pure
      [ SsIf (bin BGt (v "x") (n 1))
          (SsIf (bin BGt (v "x") (n 2)) (set "r" (n 1)) (SsBlock []))
          (set "r" (n 2))
      , SsIf (bin BEq (v "x") (n 0)) (SsBlock [set "r" (n 3)])
          (SsIf (bin BEq (v "x") (n 1)) (SsBlock [set "r" (n 4)]) (SsBlock [set "r" (n 5)]))
      , SsWhile (bin BGt (v "x") (n 0)) (SsOpAssign BSub (v "x") (n 1))
      , SsWhile (SxBool True) (SsBlock
          [ SsUnchecked [SsOpAssign BAdd (v "r") (n 1)]
          , SsIf (bin BGt (v "r") (n 100)) SsBreak (SsBlock [])
          , SsIf (bin BLt (v "r") (n 50)) SsContinue (SsBlock [])
          , SsBreak ])
      , SsRequire (bin BLt (v "r") (n 1000)) (Just (SxStr "tab\there, \"quoted\" and \\ backslash"))
      , SsAssert (bin BNe (v "r") (n 7))
      ]
  , MkSFun "store" [("k", u256)] [] Public Nonpayable
      [ SsDecl (SyNamed "Pair") "p" (Just (v "pair"))
      , SsAssign (SxField (v "p") "a") (v "k")
      , SsAssign (SxField (v "p") "b") (SxBool True)
      , SsDecl (SyMem (SyDArray u256)) "m" (Just (SxNew u256 (v "k")))
      , SsAssign (SxIndex (v "m") (n 0)) (SxLength (v "items"))
      , SsPush (v "items") (Just (v "k"))
      , SsPush (v "items") Nothing
      , SsPop (v "items")
      , SsAssign (v "mode") (SxEnumVal "Mode" "On")
      , SsDelete (v "pair")
      , SsCall "note" [v "k"]
      ]
      [("atMost", [v "k"])]
  , fun "strings" [("s", SyMem SyString)] [("r", SyMem SyString)] Public Nonpayable
      [ SsAssign (v "label") (v "s")
      , SsAssign (SxIndex (v "byName") (v "s")) (n 1)
      , SsAssign (SxIndex (v "byName") (SxStr "key")) (n 2)
      , SsAssign (v "tag") (SxStr "ab")
      , SsRequire (bin BGt (SxIndex (v "byName") (v "s")) (n 0)) (Just (v "s"))
      , set "r" (v "NAME")
      ]
  , fun "note" [("k", u256)] [] Private Nonpayable
      [SsEmit "Done" [v "k", v "mode"]]
  , fun "calls" [("r", SyNamed "IRunner"), ("to", SyAddrPay)] [] Public Payable
      [ SsLow (LtDecl "ok") (v "to") (Just (n 1))
      , SsIf (SxUn UNot (v "ok")) (SsRevert Nothing) (SsBlock [])
      , SsLow (LtSet "ok") (v "to") Nothing
      , SsLow LtNone (v "to") Nothing
      , SsTry (v "r") "run" (Just (n 0)) [n 1] [(Just "out", u256)]
          [SsEmit "Done" [v "out", SxEnumVal "Mode" "Off"]]
          (Just (Just "reason", [SsRevert (Just (v "reason"))]))
          (Just (Just "code", [SsRequireErr (bin BNe (v "code") (n 0)) "Bad" [v "code"]]))
          (Just [])
      , SsExt (v "r") "run" Nothing [SxBalance (SxEnv EvThis)]
      ]
  , fun "minmax" [("x", u256), ("y", u256)] [("", u256), ("", u256)] Internal Pure
      [ SsIf (bin BLt (v "x") (v "y")) (SsReturnTup [v "x", v "y"]) (SsBlock [])
      , SsReturnTup [v "y", v "x"]
      ]
  , fun "tuples" [("r", SyNamed "IRunner")] [("lo", u256), ("ok", SyBool)] Public View
      [ SsDeclTup [Just ("a", u256), Nothing] (TuCall (SxCall "minmax" [n 3, n 1]))
      , SsDeclTup [Just ("b", u8), Just ("c", u256)] (TuList [n 7, v "a"])
      , SsAssignTup [Just "lo", Just "ok"] (TuCall (SxExt (v "r") "pair" Nothing []))
      , SsAssignTup [Just "a", Nothing, Just "c"] (TuList [v "c", SxConv u256 (v "b"), v "a"])
      , SsReturnTup [bin BAdd (v "a") (v "lo"), v "ok"]
      ]
  , fun "qualified" [("r", SyNamed "IRunner")] [("", u256)] Public Nonpayable
      [ SsDecl (SyMem (SyNamed "IRunner.Job")) "j" (Just (SxExt (v "r") "job" Nothing []))
      , SsDecl (SyMem (SyNamed "Box")) "bx"
          (Just (SxCall "Box" [ SxEnumVal "Phase" "Done"
                              , SxCall "IRunner.Job" [SxEnumVal "IRunner.Kind" "Fast", SxField (v "j") "n"] ]))
      , SsIf (bin BEq (SxField (SxField (v "bx") "job") "kind") (SxEnumVal "IRunner.Kind" "Slow"))
          (SsRevertErr "IRunner.Busy" [SxField (v "j") "n"]) (SsBlock [])
      , SsRequireErr (bin BEq (SxField (v "bx") "phase") (SxEnumVal "Phase" "Done")) "Full" [n 1]
      , SsEmit "IRunner.Ran" [SxField (v "j") "n"]
      , SsEmit "Boxed" [SxEnv EvSender, SxMax (SyNamed "Phase")]
      , SsDecl (SyNamed "Showcase.Mode") "m" (Just (SxEnumVal "Showcase.Mode" "On"))
      , SsReturn (Just (bin BAdd (SxConv u256 (SxMax (SyNamed "IRunner.Kind"))) (SxConv u256 (v "m"))))
      ]
  ]
  (Just (MkSCtor [] [SsAssign (v "owner") (SxEnv EvSender)] [] True))
  [MkSEvent "Done" [(u256, True), (SyNamed "Mode", False)]]
  [MkSError "Bad" [u256]]
  [MkSMod "atMost" [("v", u256)]
    [SsRequire (bin BLe (v "v") (v "LIMIT")) (Just (SxStr "too big\n")), SsPlaceholder]]
  False
  (Just (MkSFun "" [] [] External Payable
    [SsOpAssign BAdd (SxIndex (v "credit") (SxEnv EvSender)) (SxEnv EvValue)] []))
  (Just (MkSFun "" [] [] External Nonpayable [SsRevertErr "Bad" [n 0]] []))

showcase :: Sprogram
showcase = MkSProgram
  [MkSStruct "Box" [("phase", SyNamed "Phase"), ("job", SyNamed "IRunner.Job")]]
  [MkSEnum "Phase" ["Init", "Done"]]
  [MkSEvent "Boxed" [(SyAddress, True), (SyNamed "Phase", False)]]
  [MkSError "Full" [u256]]
  [runner, showcaseC]
