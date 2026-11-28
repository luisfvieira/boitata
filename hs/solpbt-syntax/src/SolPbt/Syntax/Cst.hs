{-# LANGUAGE OverloadedStrings #-}

-- | Árvore sintática concreta do parser (F7, ADR 0022) e diagnósticos.
--
-- A CST segue a gramática da seção "Sintaxe concreta" da especificação, sem
-- resolver nomes: @E.V@ é um acesso a membro, @D(a)@ é uma chamada, e as
-- formas que a forma concreta de @coq/Surface.v@ não tem (@for@,
-- @do@-@while@, tuplas, argumentos nomeados, @string@) ainda estão aqui. A
-- passagem para a forma concreta ("SolPbt.Syntax.Lower") resolve os nomes,
-- reescreve os laços e rejeita o que falta formalizar.
module SolPbt.Syntax.Cst
  ( -- * Diagnósticos
    Diagnostic (..)
  , Kind (..)
  , Pos (..)
  , renderDiagnostic
    -- * CST
  , Ident
  , Ty (..)
  , Loc (..)
  , Expr (..)
  , Args (..)
  , Stmt (..)
  , StmtF (..)
  , Param (..)
  , Catch (..)
  , Contract (..)
  , Member (..)
  , MemberF (..)
  , FunAttrs (..)
  , VarAttr (..)
  , ModInv
  , TopDecl (..)
  ) where

import Data.Text (Text)
import qualified Data.Text as T
import SolPbt.Core.Interp (Binop, Mutability, Sty, Unop, Visibility)

-- * Diagnósticos

-- | Posição no texto-fonte (linha e coluna a partir de 1).
data Pos = Pos {posLine :: !Int, posCol :: !Int}
  deriving (Eq, Ord, Show)

-- | A categoria de um erro.
data Kind
  = KSyntax       -- ^ fora da gramática do Solidity (ou do MiniSol)
  | KOutOfScope   -- ^ recurso fora do MiniSol (@OUT-*@)
  | KRestriction  -- ^ restrição do MiniSol (@R-*@)
  | KPending      -- ^ no MiniSol, mas ainda não na forma concreta de Rocq
  | KType         -- ^ rejeitado pela elaboração ou pelo type checker extraídos
  deriving (Eq, Show)

data Diagnostic = Diagnostic
  { dPos :: Maybe Pos
  , dKind :: Kind
  , dCode :: Maybe Text   -- ^ @R-...@ ou @OUT-...@ da especificação
  , dMsg :: Text
  }
  deriving (Eq, Show)

-- | @arquivo:linha:coluna: erro [CÓDIGO]: mensagem@.
renderDiagnostic :: FilePath -> Diagnostic -> Text
renderDiagnostic file (Diagnostic p k c m) =
  T.pack file <> maybe "" (\(Pos l col) -> ":" <> tshow l <> ":" <> tshow col) p
    <> ": " <> kind <> maybe "" (\x -> " [" <> x <> "]") c <> ": " <> m
  where
    tshow = T.pack . show
    kind = case k of
      KSyntax -> "syntax error"
      KOutOfScope -> "outside MiniSol"
      KRestriction -> "MiniSol restriction"
      KPending -> "not yet supported"
      KType -> "type error"

-- * CST

type Ident = String

-- | Tipos como escritos: o tamanho de um array fixo é uma expressão.
data Ty
  = TyElem Sty                 -- ^ @bool@, @uintN@, @intN@, @bytesM@, @address@, @address payable@
  | TyString
  | TyBytes                    -- ^ @bytes@ dinâmico (OUT-BYTES)
  | TyName [Ident]             -- ^ @T@ ou @D.T@
  | TyMapping Ty Ty
  | TyArray Ty (Maybe Expr)
  deriving (Eq, Show)

data Loc = LMemory | LStorage | LCalldata
  deriving (Eq, Show)

data Expr
  = EBool Bool
  | ENum Integer               -- ^ decimal, já multiplicado pela unidade
  | EHex Integer Integer       -- ^ valor e número de dígitos
  | EStr String                -- ^ bytes (um 'Char' por byte), literais adjacentes já concatenados
  | EId Ident
  | EUn Unop Expr
  | EBin Binop Expr Expr
  | EAnd Expr Expr
  | EOr Expr Expr
  | ECond Expr Expr Expr
  | EIndex Expr Expr
  | EMember Expr Ident
  | ECall Expr [(Ident, Expr)] Args   -- ^ alvo, opções (@{value: v}@), argumentos
  | ETuple [Maybe Expr]               -- ^ @(a, b)@, @(a, , c)@
  | EElemType Sty                     -- ^ tipo elementar como alvo de conversão
  | EPayable                          -- ^ @payable@ como alvo de conversão
  | ETypeOf Ty                        -- ^ @type(T)@
  | ENew Ty                           -- ^ @new T@
  deriving (Eq, Show)

data Args = Positional [Expr] | Named [(Ident, Expr)]
  deriving (Eq, Show)

data Stmt = Stmt Pos StmtF
  deriving (Eq, Show)

data StmtF
  = SBlock [Stmt]
  | SUnchecked [Stmt]
  | SVarDecl Ty (Maybe Loc) Ident (Maybe Expr)
  | STupleDecl [Maybe Param] Expr
  | SExpr Expr
  | SAssign Expr (Maybe Binop) Expr
  | STupleAssign [Maybe Expr] Expr
  | SIncr Binop Expr                 -- ^ @x++@, @++x@ ('BAdd'), @x--@, @--x@ ('BSub')
  | SDelete Expr
  | SIf Expr Stmt (Maybe Stmt)
  | SWhile Expr Stmt
  | SDo Stmt Expr
  | SFor (Maybe Stmt) (Maybe Expr) (Maybe Stmt) Stmt
  | SBreak
  | SContinue
  | SReturn (Maybe Expr)
  | SPlaceholder
  | SEmit Expr Args
  | SRevertErr Expr Args
  | STry Expr [Param] [Stmt] [Catch]
  deriving (Eq, Show)

-- | Parâmetro: tipo, localização e nome (vazio se omitido).
data Param = Param Ty (Maybe Loc) Ident
  deriving (Eq, Show)

data Catch
  = CatchError Pos (Maybe Ident) [Stmt]
  | CatchPanic Pos (Maybe Ident) [Stmt]
  | CatchAll Pos [Stmt]
  deriving (Eq, Show)

type ModInv = (Ident, [Expr])

data FunAttrs = FunAttrs
  { faVis :: Maybe Visibility
  , faMut :: Maybe Mutability
  , faMods :: [ModInv]
  }
  deriving (Eq, Show)

data VarAttr = VaVis Visibility | VaConstant | VaImmutable
  deriving (Eq, Show)

data Member = Member Pos MemberF
  deriving (Eq, Show)

data MemberF
  = MVar Ty [VarAttr] Ident (Maybe Expr)
  | MStruct Ident [(Ty, Ident)]
  | MEnum Ident [Ident]
  | MEvent Ident [(Ty, Bool)]
  | MError Ident [Ty]
  | MModifier Ident [Param] [Stmt]
  | MCtor [Param] Bool [ModInv] [Stmt]
  | MFunction Ident [Param] FunAttrs [Param] (Maybe [Stmt])
  | MReceive [Param] FunAttrs [Param] (Maybe [Stmt])
  | MFallback [Param] FunAttrs [Param] (Maybe [Stmt])
  deriving (Eq, Show)

data Contract = Contract
  { ctPos :: Pos
  , ctIface :: Bool
  , ctName :: Ident
  , ctMembers :: [Member]
  }
  deriving (Eq, Show)

-- | Declarações de nível de arquivo.
data TopDecl
  = TContract Contract
  | TOther Pos Text   -- ^ struct, enum, event ou error de nível de arquivo (o recurso)
  deriving (Eq, Show)
