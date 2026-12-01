-- | O pretty-printer em casos pequenos: precedência e associatividade (os
-- valores no EVM estão em tests/semantica/test/Pretty.t.sol), o @else@
-- pendente, literais e strings, localizações.
module Unit (unitTests) where

import qualified Data.Text as T
import SolPbt.Core.Interp
import SolPbt.Syntax.Pretty
import Test.Tasty
import Test.Tasty.HUnit

ex :: Sexpr -> String
ex = T.unpack . renderDoc . prettyExpr

stm :: Sstmt -> String
stm = T.unpack . renderDoc . prettyStmt

a, b, c, d :: Sexpr
a = SxName "a"
b = SxName "b"
c = SxName "c"
d = SxName "d"

n :: Integer -> Sexpr
n = SxNum

unitTests :: TestTree
unitTests = testGroup "casos pequenos"
  [ testCase "precedência: só os parênteses necessários" $ do
      ex (SxBin BShl (SxBin BAdd (n 1) (n 1)) (n 2)) @?= "1 + 1 << 2"
      ex (SxBin BAdd (n 1) (SxBin BShl (n 1) (n 2))) @?= "1 + (1 << 2)"
      ex (SxBin BBitOr a (SxBin BBitXor b (SxBin BBitAnd c d))) @?= "a | b ^ c & d"
      ex (SxBin BBitAnd (SxBin BBitXor (SxBin BBitOr a b) c) d) @?= "((a | b) ^ c) & d"
      ex (SxBin BEq (SxBin BBitAnd a b) c) @?= "a & b == c"
      ex (SxBin BMul (SxBin BAdd a b) c) @?= "(a + b) * c"
      ex (SxOr a (SxAnd b c)) @?= "a || b && c"
      ex (SxAnd (SxOr a b) c) @?= "(a || b) && c"
      ex (SxBin BEq (SxBin BLt a b) (SxBin BLt c d)) @?= "a < b == c < d"
  , testCase "associatividade: - e / à esquerda, ** à direita" $ do
      ex (SxBin BSub (SxBin BSub a b) c) @?= "a - b - c"
      ex (SxBin BSub a (SxBin BSub b c)) @?= "a - (b - c)"
      ex (SxBin BMod (SxBin BMul a b) c) @?= "a * b % c"
      ex (SxBin BMul a (SxBin BMod b c)) @?= "a * (b % c)"
      ex (SxBin BExp a (SxBin BExp b c)) @?= "a ** b ** c"
      ex (SxBin BExp (SxBin BExp a b) c) @?= "(a ** b) ** c"
  , testCase "condicional associa à direita" $ do
      ex (SxCond a b (SxCond c d a)) @?= "a ? b : c ? d : a"
      ex (SxCond (SxCond a b c) d a) @?= "(a ? b : c) ? d : a"
      ex (SxBin BAdd (SxCond a b c) d) @?= "(a ? b : c) + d"
  , testCase "unários: - - não vira --, base de ** com parênteses" $ do
      ex (SxUn UNeg (SxUn UNeg a)) @?= "-(-a)"
      ex (SxUn UNot (SxUn UNot a)) @?= "!!a"
      ex (SxBin BExp (SxUn UNeg a) (n 2)) @?= "(-a) ** 2"
      ex (SxUn UNeg (SxBin BExp a (n 2))) @?= "-(a ** 2)"
      ex (SxUn UBitNot (SxBin BBitAnd a b)) @?= "~(a & b)"
  , testCase "pós-fixos" $ do
      ex (SxIndex (SxNew (SyUint 256) (n 3)) (n 0)) @?= "(new uint256[](3))[0]"
      ex (SxField (SxIndex a b) "x") @?= "a[b].x"
      ex (SxLength (SxField a "xs")) @?= "a.xs.length"
      ex (SxBalance (SxEnv EvThis)) @?= "address(this).balance"
      ex (SxExt (SxConv (SyNamed "I") a) "f" (Just (n 1)) [b, c]) @?= "I(a).f{value: 1}(b, c)"
      ex (SxIndex (SxBin BAdd a b) c) @?= "(a + b)[c]"
      ex (SxKeccak False [a, n 1]) @?= "keccak256(abi.encode(a, 1))"
      ex (SxIndex (SxKeccak True []) (n 0)) @?= "keccak256(abi.encodePacked())[0]"
  , testCase "literais e conversões" $ do
      ex (SxHex 1 8) @?= "0x00000001"
      ex (SxHex 0xab 2) @?= "0xab"
      ex (SxConv (SyBytes 20) (SxConv (SyUint 160) (n 5))) @?= "bytes20(uint160(5))"
      ex (SxPayable (SxConv SyAddress (n 0))) @?= "payable(address(0))"
      ex (SxMin (SyInt 8)) @?= "type(int8).min"
      ex (SxEnumVal "E" "A") @?= "E.A"
  , testCase "else pendente: if sem else no fim do ramo then ganha else {}" $ do
      stm (SsIf a (SsIf b (SsReturn Nothing) (SsBlock [])) (SsReturn Nothing))
        @?= "if (a)\n    if (b)\n        return;\n    else {}\nelse\n    return;"
      stm (SsIf a (SsWhile b (SsIf c SsBreak (SsBlock []))) (SsBlock [SsBreak]))
        @?= "if (a)\n    while (b)\n        if (c)\n            break;\n        else {}\nelse {\n    break;\n}"
      stm (SsIf a (SsIf b SsBreak (SsBlock [])) (SsBlock []))
        @?= "if (a)\n    if (b)\n        break;"
      stm (SsIf a (SsBlock [SsIf b SsBreak (SsBlock [])]) (SsBlock [SsContinue]))
        @?= "if (a) {\n    if (b)\n        break;\n} else {\n    continue;\n}"
  , testCase "else if" $
      stm (SsIf a (SsBlock [SsBreak]) (SsIf b (SsBlock [SsContinue]) (SsBlock [SsBreak])))
        @?= "if (a) {\n    break;\n} else if (b) {\n    continue;\n} else {\n    break;\n}"
  , testCase "strings: aspas, barra invertida e bytes de controle escapados" $
      stm (SsRequire a (Just (SxStr "a\"b\\c\n\tz")))
        @?= "require(a, \"a\\\"b\\\\c\\x0a\\x09z\");"
  , testCase "localizações: memory, storage e tipos valor" $ do
      stm (SsDecl (SyMem (SyDArray (SyUint 8))) "m" Nothing) @?= "uint8[] memory m;"
      stm (SsDecl (SyMapping SyAddress (SyArray SyBool 3)) "p" (Just a))
        @?= "mapping(address => bool[3]) storage p = a;"
      stm (SsDecl SyAddrPay "q" Nothing) @?= "address payable q;"
  , testCase "chamada de baixo nível e try" $ do
      stm (SsLow (LtDecl "ok") a (Just (n 1))) @?= "(bool ok, ) = a.call{value: 1}(\"\");"
      stm (SsLow (LtSet "ok") a Nothing) @?= "(ok, ) = a.call(\"\");"
      stm (SsTry a "f" Nothing [] [(Nothing, SyBool)] [] Nothing (Just (Nothing, [])) Nothing)
        @?= "try a.f() returns (bool) {} catch Panic(uint256) {}"
  ]
