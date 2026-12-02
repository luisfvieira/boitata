{-# LANGUAGE OverloadedStrings #-}

-- | O parser em casos pequenos (F7, ADR 0022): precedência, literais,
-- strings, resolução de nomes, açúcares, a reescrita dos laços, erros com o
-- identificador da especificação, o pragma de versão e as leituras de
-- @e.balance@, @e.length@, @c.push(...)@ e @c.pop()@ pela elaboração.
module ParseUnit (parseUnitTests) where

import Data.Text (Text)
import qualified Data.Text as T
import SolPbt.Core.Interp
import SolPbt.Syntax
import SolPbt.Syntax.Parser (versionAdmits)
import Test.Tasty
import Test.Tasty.HUnit

-- | Os comandos do corpo de @t@, num contrato com uma struct, um enum e uma
-- interface declarados.
body :: Text -> Either Diagnostic [Sstmt]
body s = do
  p <- parseProgram "t.sol" (wrap s)
  case contractsOf p of
    [_, MkSContract _ _ _ _ [MkSFun _ _ _ _ _ ss _] _ _ _ _ _ _ _] -> Right ss
    _ -> Left (Diagnostic Nothing KSyntax Nothing "forma inesperada")

wrap :: Text -> Text
wrap s = T.unlines
  [ "pragma solidity ^0.8.27;"
  , "interface I { function f(uint256 v) external returns (uint256); }"
  , "contract T {"
  , "  struct S { uint256 a; bool b; }"
  , "  enum E { V, W }"
  , "  function t() public {"
  , s
  , "  }"
  , "}"
  ]

stmts :: Text -> [Sstmt]
stmts s = either (error . T.unpack . renderDiagnostic "t.sol") id (body s)

-- | O lado direito de @x = e;@.
expr :: Text -> Sexpr
expr s = case stmts ("x = " <> s <> ";") of
  [SsAssign _ e] -> e
  r -> error (show r)

failsWith :: Text -> Kind -> Maybe Text -> Assertion
failsWith s k code = case body s of
  Left dg -> (dKind dg, dCode dg) @?= (k, code)
  Right r -> assertFailure ("aceito: " <> show r)

-- | Erros no nível do arquivo.
fileFailsWith :: Text -> Kind -> Maybe Text -> Assertion
fileFailsWith src k code = case parseProgram "t.sol" src of
  Left dg -> (dKind dg, dCode dg) @?= (k, code)
  Right r -> assertFailure ("aceito: " <> show r)

loads :: Text -> Assertion
loads src = case loadProgram "t.sol" src of
  Left dg -> assertFailure (T.unpack (renderDiagnostic "t.sol" dg))
  Right _ -> pure ()

a, b, c, d, x, i, n :: Sexpr
a = SxName "a"
b = SxName "b"
c = SxName "c"
d = SxName "d"
x = SxName "x"
i = SxName "i"
n = SxName "n"

num :: Integer -> Sexpr
num = SxNum

parseUnitTests :: TestTree
parseUnitTests = testGroup "parser: casos pequenos"
  [ testCase "precedência e associatividade" $ do
      expr "1 + 1 << 2" @?= SxBin BShl (SxBin BAdd (num 1) (num 1)) (num 2)
      expr "a | b ^ c & d" @?= SxBin BBitOr a (SxBin BBitXor b (SxBin BBitAnd c d))
      expr "a & b == c" @?= SxBin BEq (SxBin BBitAnd a b) c
      expr "-a ** 2" @?= SxBin BExp (SxUn UNeg a) (num 2)
      expr "a ** b ** c" @?= SxBin BExp a (SxBin BExp b c)
      expr "a - b - c" @?= SxBin BSub (SxBin BSub a b) c
      expr "a ? b : c ? d : x" @?= SxCond a b (SxCond c d x)
      expr "a || b && c" @?= SxOr a (SxAnd b c)
      expr "a < b == c < d" @?= SxBin BEq (SxBin BLt a b) (SxBin BLt c d)
      expr "-(-a)" @?= SxUn UNeg (SxUn UNeg a)
      expr "(new uint256[](3))[0]" @?= SxIndex (SxNew (SyUint 256) (num 3)) (num 0)
  , testCase "literais numéricos e unidades" $ do
      expr "1_000" @?= num 1000
      expr "2.5e3" @?= num 2500
      expr "1e18" @?= num (10 ^ (18 :: Int))
      expr "1.5 ether" @?= num (15 * 10 ^ (17 :: Int))
      expr "2 days" @?= num 172800
      expr ".5 ether" @?= num (5 * 10 ^ (17 :: Int))
      expr "0x00ff" @?= SxHex 255 4
      expr "0x00_ff" @?= SxHex 255 4
      failsWith "x = 0.5;" KRestriction (Just "R-LITERAL")
      failsWith "x = 1e200;" KRestriction (Just "R-LITERAL")
      failsWith "x = 0x1 ether;" KSyntax Nothing
      failsWith "x = 01;" KSyntax Nothing
      failsWith "x = 1__0;" KSyntax Nothing
  , testCase "strings: escapes, unicode e concatenação" $ do
      stmts "require(a, \"x\" 'y');" @?= [SsRequire a (Just (SxStr "xy"))]
      stmts "require(a, \"\\x41\\n\\t\\\\\\\"\");" @?= [SsRequire a (Just (SxStr "A\n\t\\\""))]
      stmts "require(a, \"\\u00e9\");" @?= [SsRequire a (Just (SxStr "\xc3\xa9"))]
      stmts "require(a, unicode\"é\");" @?= [SsRequire a (Just (SxStr "\xc3\xa9"))]
      failsWith "require(a, \"é\");" KSyntax Nothing
      failsWith "require(a, hex\"00\");" KRestriction (Just "R-HEX-STRING")
  , testCase "nomes: ambiente, enums, conversões, structs" $ do
      expr "msg.sender" @?= SxEnv EvSender
      expr "block.prevrandao" @?= SxEnv EvPrevrandao
      expr "address(this)" @?= SxEnv EvThis
      expr "this" @?= SxThis
      expr "E.W" @?= SxEnumVal "E" "W"
      expr "a.b" @?= SxField a "b"
      expr "a.length" @?= SxLength a
      expr "a.balance" @?= SxBalance a
      expr "I(a)" @?= SxConv (SyNamed "I") a
      expr "E(1)" @?= SxConv (SyNamed "E") (num 1)
      expr "uint(a)" @?= SxConv (SyUint 256) a
      expr "payable(a)" @?= SxPayable a
      expr "type(int8).min" @?= SxMin (SyInt 8)
      expr "S(1, true)" @?= SxCall "S" [num 1, SxBool True]
      expr "keccak256(abi.encode(a, 1))" @?= SxKeccak False [a, num 1]
      expr "keccak256(abi.encodePacked())" @?= SxKeccak True []
      expr "S({b: true, a: 1})" @?= SxCall "S" [num 1, SxBool True]
      expr "I(a).f{value: 1}(2)" @?= SxExt (SxConv (SyNamed "I") a) "f" (Just (num 1)) [num 2]
      failsWith "x = f({a: 1});" KRestriction (Just "R-NAMED-ARGS")
  , testCase "comandos e açúcares" $ do
      stmts "x++; --x;" @?= [SsOpAssign BAdd x (num 1), SsOpAssign BSub x (num 1)]
      stmts "a.push(1); a.push(); a.pop();" @?= [SsPush a (Just (num 1)), SsPush a Nothing, SsPop a]
      stmts "a.push(1, 2);" @?= [SsExt a "push" Nothing [num 1, num 2]]
      stmts "require(a, E2(1)); revert E2(2); revert(); assert(a);"
        @?= [SsRequireErr a "E2" [num 1], SsRevertErr "E2" [num 2], SsRevert Nothing, SsAssert a]
      stmts "(bool ok, ) = a.call{value: 1}(\"\"); (ok, ) = a.call(\"\"); a.call(\"\");"
        @?= [SsLow (LtDecl "ok") a (Just (num 1)), SsLow (LtSet "ok") a Nothing, SsLow LtNone a Nothing]
      stmts "(uint p, , bool q) = g(); (x, , y) = (1, a, b); return (x, a);"
        @?= [ SsDeclTup [Just ("p", SyUint 256), Nothing, Just ("q", SyBool)] (TuCall (SxCall "g" []))
            , SsAssignTup [Just "x", Nothing, Just "y"] (TuList [num 1, a, b])
            , SsReturnTup [x, a] ]
      stmts "uint256[] memory m = new uint256[](2); S storage p = s;"
        @?= [ SsDecl (SyMem (SyDArray (SyUint 256))) "m" (Just (SxNew (SyUint 256) (num 2)))
            , SsDecl (SyNamed "S") "p" (Just (SxName "s")) ]
      stmts "if (a) if (b) x = 1; else {} else x = 2;"
        @?= [SsIf a (SsIf b (SsAssign x (num 1)) (SsBlock [])) (SsAssign x (num 2))]
  , testCase "for e do-while sem continue: um while" $ do
      stmts "for (uint i = 0; i < n; i++) { x += i; }"
        @?= [SsBlock [ SsDecl (SyUint 256) "i" (Just (num 0))
                     , SsWhile (SxBin BLt i n) (SsBlock [SsBlock [SsOpAssign BAdd x i], SsOpAssign BAdd i (num 1)]) ]]
      stmts "for (;;) break;" @?= [SsWhile (SxBool True) SsBreak]
      stmts "do x++; while (x < n);"
        @?= [SsWhile (SxBool True) (SsBlock [SsOpAssign BAdd x (num 1), SsIf (SxUn UNot (SxBin BLt x n)) SsBreak (SsBlock [])])]
  , testCase "for com continue: laço interno de uma volta" $
      stmts "for (; i < n; i++) { if (a) continue; x++; }"
        @?= [SsWhile (SxBin BLt i n) (SsBlock
              [ SsWhile (SxBool True) (SsBlock
                  [SsBlock [SsIf a SsBreak (SsBlock []), SsOpAssign BAdd x (num 1)], SsBreak])
              , SsOpAssign BAdd i (num 1) ])]
  , testCase "for com continue e break: variável nova" $
      stmts "for (; i < n; i++) { if (a) continue; if (b) break; while (c) { break; } }"
        @?= [SsBlock
              [ SsDecl SyBool "$brk0" (Just (SxBool False))
              , SsWhile (SxBin BLt i n) (SsBlock
                  [ SsWhile (SxBool True) (SsBlock
                      [ SsBlock [ SsIf a SsBreak (SsBlock [])
                                , SsIf b (SsBlock [SsAssign (SxName "$brk0") (SxBool True), SsBreak]) (SsBlock [])
                                , SsWhile c (SsBlock [SsBreak]) ]
                      , SsBreak ])
                  , SsIf (SxName "$brk0") SsBreak (SsBlock [])
                  , SsOpAssign BAdd i (num 1) ]) ]]
  , testCase "restrições e recursos fora do MiniSol" $ do
      fileFailsWith "contract A is B {}" KOutOfScope (Just "OUT-INHERITANCE")
      fileFailsWith "library L {}" KOutOfScope (Just "OUT-LIBRARY")
      fileFailsWith "import \"a.sol\";" KOutOfScope (Just "OUT-IMPORT")
      fileFailsWith "pragma solidity ^0.7.0; contract A {}" KSyntax Nothing
      fileFailsWith "pragma experimental SMTChecker; contract A {}" KRestriction (Just "R-PRAGMA")
      fileFailsWith "contract A { function f(uint[] calldata v) external {} }" KRestriction (Just "R-CALLDATA")
      fileFailsWith "contract A { event E() anonymous; }" KRestriction (Just "R-EVENT-ANON")
      fileFailsWith "contract A { function() external f; }" KOutOfScope (Just "OUT-FUNCTION-TYPE")
      fileFailsWith "contract A { bytes b; }" KOutOfScope (Just "OUT-BYTES")
      failsWith "x = y = 1;" KRestriction (Just "R-ASSIGN-STMT")
      failsWith "x = a[i++];" KRestriction (Just "R-ASSIGN-STMT")
      failsWith "x + 1;" KRestriction (Just "R-EXPR-STMT")
      failsWith "f().a = 1;" KRestriction (Just "R-LVALUE")
      failsWith "x = [1, 2];" KRestriction (Just "R-ARRAY-LITERAL")
      failsWith "x = keccak256(a);" KOutOfScope (Just "OUT-BUILTIN")
      failsWith "x = keccak256(abi.encodeWithSelector(s, a));" KOutOfScope (Just "OUT-BUILTIN")
      failsWith "x = keccak256(abi.encodeWithSignature(\"f(uint256)\", a));" KOutOfScope (Just "OUT-BUILTIN")
      failsWith "x = sha256(abi.encode(a));" KOutOfScope (Just "OUT-BUILTIN")
      failsWith "keccak256(abi.encode(a));" KRestriction (Just "R-EXPR-STMT")
      failsWith "x = tx.origin;" KOutOfScope (Just "OUT-ENV")
      failsWith "x = abi.encode(a);" KOutOfScope (Just "OUT-ABI")
      failsWith "assembly {}" KOutOfScope (Just "OUT-ASSEMBLY")
      failsWith "x = new T();" KOutOfScope (Just "OUT-CREATE")
      failsWith "a.call{gas: 1}(\"\");" KRestriction (Just "R-CALL")
      failsWith "a.call(\"x\");" KRestriction (Just "R-CALL")
      failsWith "uint msg = 1;" KRestriction (Just "R-SHADOW")
      failsWith "(p, p) = g();" KRestriction (Just "R-TUPLE")
      failsWith "x = (1, 2);" KRestriction (Just "R-TUPLE")
      failsWith "(p, q) = ((1, 2), 3);" KRestriction (Just "R-TUPLE")
      failsWith "(p, q) += (1, 2);" KRestriction (Just "R-TUPLE")
      failsWith "(p, q) = (1, );" KSyntax Nothing
  , testCase "posição do erro" $
      case parseProgram "t.sol" "contract A {\n  function f() public {\n    x = y = 1;\n  }\n}\n" of
        Left dg -> (dPos dg, dCode dg) @?= (Just (Pos 3 11), Just "R-ASSIGN-STMT")
        Right _ -> assertFailure "aceito"
  , testCase "pragma de versão (solc 0.8.39)" $ do
      let v s = versionAdmits s (0, 8, 39)
      map v ["^0.8.0", "^0.8.39", ">=0.8.20 <0.9.0", "0.8.39", "0.8", "0.8.x", "~0.8.30", "^0.7.0 || ^0.8.0", "0.8.30 - 0.8.39", ">= 0.8.0"]
        @?= replicate 10 (Just True)
      map v ["^0.8.40", "^0.7.0", ">0.8.39", "<0.8.39", "~0.8.40", "=0.8.38"] @?= replicate 6 (Just False)
      v "abc" @?= Nothing
  , testCase "elaboração: campo chamado balance ou length; push e pop de interface" $ do
      loads $ T.unlines
        [ "contract C {"
        , "  struct A { uint256 balance; uint256 length; }"
        , "  A acct;"
        , "  function f() public view returns (uint256) { return acct.balance + acct.length + address(this).balance; }"
        , "}" ]
      loads $ T.unlines
        [ "interface Q { function push(uint256 v) external; function pop() external; }"
        , "contract C {"
        , "  uint256[] xs;"
        , "  function f(Q q) public { q.push(1); q.pop(); xs.push(2); xs.pop(); }"
        , "}" ]
  , testCase "dica na rejeição pela elaboração" $
      case loadProgram "t.sol" "contract C { function f(address payable a) public { a.transfer(1); } }" of
        Left dg -> (dKind dg, dCode dg) @?= (KType, Just "OUT-ADDRESS-MEMBER")
        Right _ -> assertFailure "aceito"
  , testCase "dica na rejeição de keccak256" $ do
      let rejected src want = case loadProgram "t.sol" src of
            Left dg -> do
              (dKind dg, dCode dg) @?= (KType, want)
              assertBool (T.unpack (dMsg dg)) ("abi.encode" `T.isInfixOf` dMsg dg)
            Right _ -> assertFailure "aceito"
      rejected (T.unlines
        [ "contract C {"
        , "  struct S { uint256 x; }"
        , "  function f(uint256[] memory xs) public pure returns (bytes32) { return keccak256(abi.encode(xs)); }"
        , "  function g() public pure returns (bytes32) { return keccak256(abi.encode(S(1))); }"
        , "}" ]) (Just "R-KECCAK-VALUE")
      rejected "contract C { function f(uint256 x) public pure returns (bytes32) { return keccak256(abi.encodePacked(x, 1 + 2)); } }"
        Nothing
  , testCase "nível de arquivo e nomes qualificados (F13c)" $ do
      let src = T.unlines
            [ "struct P { uint256 a; D.K k; }"
            , "enum F { X, Y }"
            , "event Ev(uint256 v);"
            , "error Er(uint256 v);"
            , "contract D { struct S { uint256 a; bool b; } enum K { V, W } event Moved(uint256 v); error Bad(); }"
            , "contract T {"
            , "  function t() public {"
            , "    D.S memory s = D.S({b: true, a: 1});"
            , "    D.K k = D.K.W;"
            , "    F f = F.Y;"
            , "    emit D.Moved(1); emit Ev(2);"
            , "    revert D.Bad();"
            , "    require(true, D.Bad());"
            , "    x = D.K(1); x = D.missing; x = type(D.K).max;"
            , "  }"
            , "}" ]
      case parseProgram "t.sol" src of
        Left dg -> assertFailure (T.unpack (renderDiagnostic "t.sol" dg))
        Right (MkSProgram fsts fens fevs fers cs) -> do
          fsts @?= [MkSStruct "P" [("a", SyUint 256), ("k", SyNamed "D.K")]]
          fens @?= [MkSEnum "F" ["X", "Y"]]
          fevs @?= [MkSEvent "Ev" [(SyUint 256, False)]]
          fers @?= [MkSError "Er" [SyUint 256]]
          case cs of
            [_, MkSContract _ _ _ _ [MkSFun _ _ _ _ _ ss _] _ _ _ _ _ _ _] ->
              ss @?=
                [ SsDecl (SyMem (SyNamed "D.S")) "s" (Just (SxCall "D.S" [num 1, SxBool True]))
                , SsDecl (SyNamed "D.K") "k" (Just (SxEnumVal "D.K" "W"))
                , SsDecl (SyNamed "F") "f" (Just (SxEnumVal "F" "Y"))
                , SsEmit "D.Moved" [num 1], SsEmit "Ev" [num 2]
                , SsRevertErr "D.Bad" []
                , SsRequireErr (SxBool True) "D.Bad" []
                , SsAssign x (SxConv (SyNamed "D.K") (num 1)), SsAssign x (SxName "D.missing")
                , SsAssign x (SxMax (SyNamed "D.K")) ]
            _ -> assertFailure (show cs)
  ]
