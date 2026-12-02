-- | API de execução sobre o interpretador extraído (F4).
--
-- Um 'World' guarda o programa (já aceito pelo type checker extraído), o
-- estado global, o bloco corrente e o fuel por transação. As transações
-- são executadas pelo interpretador provado em @coq/@:
--
-- * por T5, uma transação revertida ou inválida devolve o mundo inalterado;
-- * por T3, como o programa é bem tipado e o estado só muda por esta API, o
--   interpretador nunca fica preso. Se ficar, é um bug na base de confiança
--   (extração ou realizadores), e a exceção 'InterpreterStuck' é lançada.
module SolPbt.Core.World
  ( -- * Mundo
    World
  , worldProgram
  , worldState
  , worldBlock
  , worldFuel
  , worldLog
  , lastEvents
  , TypeError (..)
  , renderTypeError
  , newWorld
  , newWorldFromSource
  , withFuel
    -- * Programas, tipos e valores (reexportados da sintaxe extraída)
  , Program
  , Contract
  , Ty (..)
  , Value (..)
  , Dval (..)
  , Mutability (..)
  , stateVariables
    -- * Endereços e valores
  , Address
  , uint
  , int
  , bytes
  , address
  , bool
  , stringV
  , arrayV
  , structV
  , renderValue
  , renderAddress
    -- * Bloco
  , setBlock
  , warp
  , roll
  , setPrevrandao
  , blockInfo
    -- * Transações
  , Outcome (..)
  , Revert (..)
  , renderOutcome
  , Event (..)
  , renderEvent
  , isSuccess
  , deployAt
  , deploy
  , call
  , query
  , deployAtWith
  , deployWith
  , callWith
  , queryWith
  , send
  , TxSpec (..)
  , runTx
  , runSequence
    -- * Leitura do estado
  , getter
  , readVar
  , readPath
  , arrayLength
  , Selector (..)
  , mappingEntries
  , codeAt
    -- * Ether (ADR 0017)
  , etherBalance
  , deal
    -- * Interface externa
  , EntryKind (..)
  , EntrySig (..)
  , externalInterface
  , findContract
  , contractName
  , constructorParams
  , constructorPayable
  , receiveEntry
  , fallbackEntry
  , contractEvents
    -- * Erros internos
  , InterpreterStuck (..)
  ) where

import Control.Exception (Exception, throw)
import Data.Foldable (toList)
import Data.List (find, nub)
import qualified Data.Map.Strict as Map
import Data.Sequence (Seq, (><))
import qualified Data.Sequence as Seq
import Numeric (showHex)
import SolPbt.Core.Interp hiding (Result (..))
import qualified SolPbt.Core.Interp as Interp
import SolPbt.Core.Utf8 (encodeUtf8, renderStringLit)

type Address = Integer

data World = World
  { worldProgram :: Program
  , worldState :: State
  , worldBlock :: Block
  , worldFuel :: Integer
  , worldNextAddress :: Address
  , worldEvents :: Seq Event
  , lastEvents :: [Event]
    -- ^ eventos da última transação executada (vazio se ela reverteu, foi
    -- inválida ou esgotou o fuel)
  }

-- | Todos os eventos emitidos pelas transações bem-sucedidas, em ordem: o log
-- global @L@ da especificação (ADR 0014).
worldLog :: World -> [Event]
worldLog = toList . worldEvents

-- | Por que o programa foi rejeitado. O type checker é booleano (T4); a
-- localização do erro usa as checagens por declaração extraídas.
data TypeError
  = DuplicateContracts [String]
  | ElaborationFailed String [String]
    -- ^ contrato e as declarações que não se elaboram (forma concreta mal
    -- tipada: tipo comum indefinido, literal que não cabe, conversão
    -- inválida...); @["tipos"]@ quando o problema são as declarações de tipos
  | IllTypedContract String [String]
    -- ^ contrato e as declarações rejeitadas; lista vazia quando o problema
    -- são os nomes dos membros (repetidos ou iguais a um contrato)
  | InvalidInterfaces [String]
    -- ^ interfaces mal formadas; lista vazia quando um membro de contrato tem
    -- o nome de uma interface
  deriving (Eq, Show)

renderTypeError :: TypeError -> String
renderTypeError (DuplicateContracts cs) = "contratos com nomes repetidos: " <> unwords cs
renderTypeError (ElaborationFailed c ds) = "contrato " <> c <> ": declarações mal tipadas "
  <> "(elaboração): " <> unwords ds
renderTypeError (IllTypedContract c []) =
  "contrato " <> c <> ": nomes de membros repetidos ou iguais ao de um contrato"
renderTypeError (IllTypedContract c ds) = "contrato " <> c <> ": declarações mal tipadas: "
  <> unwords ds
renderTypeError (InvalidInterfaces []) =
  "um membro de contrato tem o nome de uma interface ou de uma declaração de nível de arquivo"
renderTypeError (InvalidInterfaces is) = "interfaces mal formadas: " <> unwords is

-- | Cria o mundo vazio para um programa, se ele for bem tipado.
newWorld :: Program -> Either TypeError World
newWorld p
  | typecheck p = Right (World p emptyState defaultBlock defaultFuel firstAddress Seq.empty [])
  | length (nub names) /= length names = Left (DuplicateContracts dups)
  | otherwise = case [c | c <- p, not (checkContract p c)] of
      (c : _) -> Left (IllTypedContract (cName c) (badDecls c))
      [] -> Left (DuplicateContracts [])
  where
    names = map cName p
    dups = nub [n | n <- names, length (filter (== n) names) > 1]
    badDecls c@(MkContract _ vs fs k evs ers rv fb) =
      [vdName v | v <- vs, not (checkVar c v)]
      <> ["receive" | Just f <- [rv], not (checkFun p c f)]
      <> ["fallback" | Just f <- [fb], not (checkFun p c f)]
      <> [funLabel (fdName f) | f <- fs, not (checkFun p c f)]
      <> ["constructor" | Just cd <- [k], not (checkCtor p c cd)]
      <> [n | e@(MkEvent n _) <- evs, not (checkEvent e)]
      <> [n | e@(MkError n _) <- ers, not (checkError e)]

-- | Cria o mundo vazio para um programa na sintaxe concreta: confere as
-- interfaces (ADR 0018), elabora cada contrato (ADR 0010) com a tabela de
-- interfaces externas do programa e cria o mundo com a forma anotada. As
-- interfaces não entram no programa anotado.
newWorldFromSource :: Sprogram -> Either TypeError World
newWorldFromSource sp
  | not (progOk sp) = Left $ case () of
      _ | length (nub names) /= length names ->
            DuplicateContracts (nub [n | n <- names, length (filter (== n) names) > 1])
        | (n : _) <- [n | c@(MkSContract n _ _ _ _ _ _ _ _ False _ _) <- cs, not (tdeclsOk c)] ->
            ElaborationFailed n ["tipos"]
        | otherwise ->
            InvalidInterfaces [n | c@(MkSContract n _ _ _ _ _ _ _ _ True _ _) <- cs, not (ifaceOk sp c)]
  | otherwise = traverse elab (scopedContracts sp) >>= newWorld
  where
    cs = contractsOf sp
    MkSProgram fss fes fevs fers _ = sp
    names = [n | MkSContract n _ _ _ _ _ _ _ _ _ _ _ <- cs]
      <> [n | MkSStruct n _ <- fss] <> [n | MkSEnum n _ <- fes]
      <> [n | MkSEvent n _ <- fevs] <> [n | MkSError n _ <- fers]
    x = xtableOf sp
    elab c@(MkSContract n _ _ vs0 _ _ _ _ _ _ _ _) = case elabContractIn x c of
      Just c' -> Right c'
      Nothing -> Left (ElaborationFailed n bad)
      where
        bad
          | not (constsOk c) = ["tipos"]
          | otherwise = case prepContract c of
              Nothing -> ["constantes ou modificadores"]
              Just c0@(MkSContract _ _ _ vs fs k _ _ _ _ rv fb) -> case header x c0 of
                Nothing -> ["tipos"]
                Just h ->
                  [v | d@(MkSVar v _ _ _ _) <- vs0, not (constOk x c c0 h d)]
                  <> [v | d@(MkSVar v _ _ _ _) <- vs, Nothing <- [elabVar x c0 h d]]
                  <> [funLabel f | d@(MkSFun f _ _ _ _ _ _) <- fs, Nothing <- [elabFun x c0 h d]]
                  <> ["constructor" | Just d <- [k], Nothing <- [elabCtor x c0 h d]]
                  <> ["receive" | Just d <- [rv], Nothing <- [elabFun x c0 h d]]
                  <> ["fallback" | Just d <- [fb], Nothing <- [elabFun x c0 h d]]

-- | Nome de uma função num erro: a função privada @#m@ que a elaboração
-- acrescenta para conferir o modificador @m@ (ADR 0016) aparece como ele.
funLabel :: String -> String
funLabel ('#' : m) = "modifier " <> m
funLabel f = f

defaultBlock :: Block
defaultBlock = MkBlock 1 1 0

-- | Fuel por transação. Uma transferência do MyTokenM1 usa algumas centenas.
defaultFuel :: Integer
defaultFuel = 1000000

-- | Endereços atribuídos por 'deploy'. A derivação real (keccak de remetente e
-- nonce) não é modelada: quem escolhe o endereço é o chamador (seção
-- "Transações" da especificação).
firstAddress :: Address
firstAddress = 0xC0000000

withFuel :: Integer -> World -> World
withFuel f w = w {worldFuel = f}

cName :: Contract -> String
cName (MkContract n _ _ _ _ _ _ _) = n

vdName :: Var_decl -> String
vdName (MkVar n _ _ _ _) = n

-- | Variáveis de estado de um contrato, com os tipos, na ordem de declaração.
stateVariables :: Contract -> [(String, Ty)]
stateVariables (MkContract _ vs _ _ _ _ _ _) = [(n, t) | MkVar n t _ _ _ <- vs]

fdName :: Fun_decl -> String
fdName (MkFun n _ _ _ _ _) = n

-- * Valores
--
-- Argumentos e resultados de transações são valores profundos (ADR 0013): um
-- escalar ('DVal'), um array ('DArr') ou uma struct ('DTup', os campos na
-- ordem da declaração).

uint :: Integer -> Dval
uint = DVal . VInt

-- | Valor de um @intN@ (o inteiro matemático, negativo ou não).
int :: Integer -> Dval
int = DVal . VInt

-- | Valor de um @bytesM@: o inteiro sem sinal cujo byte mais significativo é o
-- primeiro (@bytes 0x1234@ é @hex"1234"@ em @bytes2@).
bytes :: Integer -> Dval
bytes = DVal . VInt

address :: Address -> Dval
address = DVal . VInt

bool :: Bool -> Dval
bool = DVal . VBool

-- | Uma @string@ com o texto dado (codificado em UTF-8, ADR 0031).
stringV :: String -> Dval
stringV = DVal . VStr . encodeUtf8

-- | Um array (fixo ou dinâmico) com os elementos dados.
arrayV :: [Dval] -> Dval
arrayV = DArr

-- | Uma struct, com os valores dos campos na ordem da declaração.
structV :: [Dval] -> Dval
structV = DTup

renderValue :: Dval -> String
renderValue (DVal v) = renderScalar v
renderValue (DArr ds) = "[" <> commaSep (map renderValue ds) <> "]"
renderValue (DTup ds) = "(" <> commaSep (map renderValue ds) <> ")"

renderScalar :: Value -> String
renderScalar (VBool b) = if b then "true" else "false"
renderScalar (VInt z) = show z
renderScalar (VPtr s ks) = "<storage " <> s <> concatMap (\k -> "[" <> show k <> "]") ks <> ">"
renderScalar (VRef r) = "<memory " <> show r <> ">"
renderScalar (VStr s) = renderStringLit s

-- * Bloco

renderAddress :: Address -> String
renderAddress a = "0x" <> showHex a ""

setBlock :: Block -> World -> World
setBlock b w = w {worldBlock = b}

-- | Muda @block.timestamp@.
warp :: Integer -> World -> World
warp t w = let MkBlock _ n r = worldBlock w in w {worldBlock = MkBlock t n r}

-- | Muda @block.number@.
roll :: Integer -> World -> World
roll n w = let MkBlock t _ r = worldBlock w in w {worldBlock = MkBlock t n r}

setPrevrandao :: Integer -> World -> World
setPrevrandao r w = let MkBlock t n _ = worldBlock w in w {worldBlock = MkBlock t n r}

-- | O bloco corrente: @(block.timestamp, block.number, block.prevrandao)@.
blockInfo :: World -> (Integer, Integer, Integer)
blockInfo w = let MkBlock t n r = worldBlock w in (t, n, r)

-- * Transações

data Revert
  = RevertEmpty            -- ^ sem dados (ex.: argumento inválido, função inexistente)
  | RevertError String     -- ^ @Error(string)@
  | RevertPanic Integer    -- ^ @Panic(uint256)@
  | RevertCustom String [Dval]
    -- ^ erro customizado: a assinatura canônica (@Bad(uint256,(address,uint64))@)
    -- e os argumentos
  deriving (Eq, Show)

-- | Um evento emitido: o contrato emissor, o nome do evento e os argumentos
-- (inclusive os @indexed@, pelo valor; os tópicos do EVM não são modelados).
data Event = Event
  { eventEmitter :: Address
  , eventName :: String
  , eventArgs :: [Dval]
  }
  deriving (Eq, Show)

renderEvent :: Event -> String
renderEvent (Event _ n ds) = n <> "(" <> commaSep (map renderValue ds) <> ")"

data Outcome
  = Success [Dval]
  | Reverted Revert
  | Invalid                -- ^ transação inválida; o estado não muda
  | OutOfFuel              -- ^ fuel esgotado; o estado não muda
  deriving (Eq, Show)

isSuccess :: Outcome -> Bool
isSuccess (Success _) = True
isSuccess _ = False

renderOutcome :: Outcome -> String
renderOutcome (Success []) = "ok"
renderOutcome (Success vs) = "ok (" <> commaSep (map renderValue vs) <> ")"
renderOutcome (Reverted RevertEmpty) = "revert"
renderOutcome (Reverted (RevertError m)) = "revert Error(" <> show m <> ")"
renderOutcome (Reverted (RevertPanic c)) =
  "revert Panic(0x" <> showHex c "" <> ")" <> maybe "" (\d -> ": " <> d) (lookup c panics)
  where
    panics = [(0x01, "assert falhou"), (0x11, "estouro aritmético"), (0x12, "divisão por zero")]
renderOutcome (Reverted (RevertCustom sig ds)) =
  "revert " <> takeWhile (/= '(') sig <> "(" <> commaSep (map renderValue ds) <> ")"
renderOutcome Invalid = "transação inválida"
renderOutcome OutOfFuel = "fuel esgotado"

commaSep :: [String] -> String
commaSep [] = ""
commaSep [x] = x
commaSep (x : xs) = x <> ", " <> commaSep xs

-- | Exceção para uma configuração presa, que o teorema T3 exclui.
newtype InterpreterStuck = InterpreterStuck String
  deriving (Show)

instance Exception InterpreterStuck

execute :: Tx -> World -> (Outcome, World)
execute t w = case interpTx (worldFuel w) (worldProgram w) (worldState w) t of
  Interp.Ok (r, sg) ->
    let evs = case r of
          TxSuccess _ l -> [Event a n ds | MkLog a n ds <- l]
          _ -> []
    in ( toOutcome r
       , w { worldState = sg
           , worldEvents = if null evs then worldEvents w else worldEvents w >< Seq.fromList evs
           , lastEvents = evs } )
  Interp.OutOfFuel -> (OutOfFuel, w {lastEvents = []})
  Interp.Stuck -> throw (InterpreterStuck (describe t))
  where
    describe (TxCall f a fn _ _ _) = "chamada " <> fn <> " de " <> show f <> " para " <> show a
    describe (TxDeploy f a c _ _ _) = "implantação de " <> c <> " por " <> show f <> " em " <> show a
    describe (TxSend f a _ _) = "envio de ether de " <> show f <> " para " <> show a

toOutcome :: Tx_result -> Outcome
toOutcome (TxSuccess vs _) = Success vs
toOutcome (TxReverted e) = Reverted (case e of
  RNone -> RevertEmpty
  RError m -> RevertError m
  RPanic c -> RevertPanic c
  RCustom sig ds -> RevertCustom sig ds)
toOutcome TxInvalid = Invalid

-- | Implanta o contrato @c@ em @addr@, com remetente @from@, sem valor.
deployAt :: Address -> Address -> String -> [Dval] -> World -> (Outcome, World)
deployAt = deployAtWith 0

-- | Como 'deployAt', enviando @v@ wei ao construtor (ADR 0017).
deployAtWith :: Integer -> Address -> Address -> String -> [Dval] -> World -> (Outcome, World)
deployAtWith v from addr c args w = execute (TxDeploy from addr c args v (worldBlock w)) w

-- | Implanta no próximo endereço livre e devolve esse endereço.
deploy :: Address -> String -> [Dval] -> World -> (Outcome, Address, World)
deploy = deployWith 0

deployWith :: Integer -> Address -> String -> [Dval] -> World -> (Outcome, Address, World)
deployWith v from c args w =
  let free a = not (hasCode (worldState w) a) && a /= from
      addr = until free (+ 1) (worldNextAddress w)
      (o, w') = deployAtWith v from addr c args w
      w'' = if isSuccess o then w' {worldNextAddress = addr + 1} else w'
  in (o, addr, w'')

-- | Chama a função (ou getter) @f@ do contrato em @to@, com remetente @from@,
-- sem valor.
call :: Address -> Address -> String -> [Dval] -> World -> (Outcome, World)
call = callWith 0

-- | Como 'call', enviando @v@ wei (ADR 0017). Valor para uma função que não é
-- @payable@ reverte; valor acima do saldo do remetente torna a transação
-- inválida.
callWith :: Integer -> Address -> Address -> String -> [Dval] -> World -> (Outcome, World)
callWith v from to f args w = execute (TxCall from to f args v (worldBlock w)) w

-- | Transação com dados vazios e valor @v@ (ADR 0019): executa o @receive@ do
-- contrato em @to@ (ou o @fallback@); para uma conta sem código, só transfere.
send :: Integer -> Address -> Address -> World -> (Outcome, World)
send v from to w = execute (TxSend from to v (worldBlock w)) w

-- | Como 'call', mas descarta o novo estado (consulta sem efeito).
query :: Address -> Address -> String -> [Dval] -> World -> Outcome
query from to f args = fst . call from to f args

queryWith :: Integer -> Address -> Address -> String -> [Dval] -> World -> Outcome
queryWith v from to f args = fst . callWith v from to f args

data TxSpec
  = CallTx Address Address String [Dval]        -- ^ remetente, destino, função, argumentos
  | CallValueTx Address Address String [Dval] Integer
    -- ^ chamada com valor em wei (ADR 0017)
  | DeployTx Address Address String [Dval]      -- ^ remetente, endereço, contrato, argumentos
  | SendTx Address Address Integer              -- ^ dados vazios com valor (ADR 0019)
  deriving (Eq, Show)

runTx :: TxSpec -> World -> (Outcome, World)
runTx (CallTx f a fn args) = call f a fn args
runTx (CallValueTx f a fn args v) = callWith v f a fn args
runTx (DeployTx f a c args) = deployAt f a c args
runTx (SendTx f a v) = send v f a

-- | Executa uma sequência, cada transação a partir do estado deixado pela
-- anterior, e devolve o resultado de cada uma.
runSequence :: [TxSpec] -> World -> ([(TxSpec, Outcome)], World)
runSequence [] w = ([], w)
runSequence (t : ts) w =
  let (o, w1) = runTx t w
      (rs, w2) = runSequence ts w1
  in ((t, o) : rs, w2)

-- * Leitura do estado

-- | Valor devolvido pelo getter público @f@ (sem alterar o estado).
getter :: Address -> String -> [Dval] -> World -> Maybe Dval
getter addr f args w = case query 0 addr f args w of
  Success [v] -> Just v
  _ -> Nothing

-- | Lê diretamente o storage: a variável @s@ (de qualquer visibilidade) do
-- contrato em @addr@, seguindo as chaves de mapeamento. Chaves ausentes valem
-- o padrão do tipo. 'Nothing' se o caminho não leva a um valor escalar.
readVar :: Address -> String -> [Dval] -> World -> Maybe Dval
readVar addr s keys w = do
  ks <- traverse dkey keys
  readPath addr s (map SelKey ks) w

-- | Lê diretamente o storage seguindo seletores: chaves de mapeamento
-- ('SelKey', já codificadas), campos de struct ('SelField', pelo índice) e
-- índices de array ('SelIdx', sem verificar o comprimento). 'Nothing' se o
-- caminho não leva a um valor escalar.
readPath :: Address -> String -> [Selector] -> World -> Maybe Dval
readPath addr s ks w = do
  sv <- readStorage (worldState w) addr s ks
  case sv of
    SVal v -> Just (DVal v)
    _ -> Nothing

-- | Codificação de uma chave de mapeamento dada como valor profundo escalar.
dkey :: Dval -> Maybe Integer
dkey (DVal v) = keyOf v
dkey _ = Nothing

-- | Comprimento do array no caminho dado.
arrayLength :: Address -> String -> [Selector] -> World -> Maybe Integer
arrayLength addr s ks w = do
  sv <- readStorage (worldState w) addr s ks
  case sv of
    SFix _ n _ -> Just n
    SDyn _ n _ -> Just n
    _ -> Nothing

-- | Entradas com valor escalar do mapeamento @s@ do contrato em @addr@
-- (depois das chaves @keys@): a chave codificada como inteiro e o valor.
-- Só aparecem as chaves já escritas; as demais valem o padrão do tipo.
-- Serve a invariantes que quantificam sobre todas as chaves, como "a soma de
-- @balanceOf@ é @totalSupply@". 'Nothing' se o caminho não leva a um
-- mapeamento de valores escalares.
mappingEntries :: Address -> String -> [Dval] -> World -> Maybe [(Integer, Dval)]
mappingEntries addr s keys w = do
  ks <- traverse dkey keys
  sv <- readStorage (worldState w) addr s (map SelKey ks)
  case sv of
    SMap _ m -> traverse scalar (Map.toList m)
    _ -> Nothing
  where
    scalar (k, SVal v) = Just (k, DVal v)
    scalar _ = Nothing

-- | Nome do contrato implantado em @addr@.
codeAt :: Address -> World -> Maybe String
codeAt addr w = codeOf (worldState w) addr

-- * Ether

-- | Saldo em wei da conta @addr@ (0 para uma conta inexistente).
etherBalance :: Address -> World -> Integer
etherBalance addr w = balanceOf (worldState w) addr

-- | Define o saldo da conta @addr@, como a alocação inicial de uma rede de
-- testes (o @vm.deal@ do Foundry). É a única alteração de estado fora de uma
-- transação: ela preserva o invariante de T3 ([set_balance_ok] em
-- @coq/TypeSafety.v@), desde que o saldo caiba em @uint256@.
deal :: Address -> Integer -> World -> World
deal addr n w
  | n < 0 || n >= 2 ^ (256 :: Int) = error ("deal: saldo fora de uint256: " <> show n)
  | otherwise = w {worldState = setBalance (worldState w) addr n}

-- * Interface externa

data EntryKind = FunctionEntry | GetterEntry
  deriving (Eq, Show)

-- | Uma entrada da interface externa: o que uma transação pode chamar.
data EntrySig = EntrySig
  { entryName :: String
  , entryKind :: EntryKind
  , entryParams :: [Ty]
  , entryReturns :: [Ty]
  , entryMutability :: Mutability
  }
  deriving (Eq, Show)

-- | Funções @public@/@external@ e getters das variáveis @public@, como o
-- despacho do interpretador ('dispatch') as vê.
externalInterface :: Contract -> [EntrySig]
externalInterface c@(MkContract _ vs fs _ _ _ _ _) =
  [ EntrySig n FunctionEntry (map snd ps) (map snd rs) m
  | MkFun n ps rs _ m _ <- fs, isFun (dispatch c n) ]
  <> [ EntrySig n GetterEntry keys rets View
     | MkVar n t _ _ _ <- vs, isGetter (dispatch c n), let (keys, rets) = getterSig t ]
  where
    isFun (Just (EntFun _)) = True
    isFun _ = False
    isGetter (Just (EntGetter _)) = True
    isGetter _ = False

findContract :: String -> World -> Maybe Contract
findContract n w = find ((== n) . cName) (worldProgram w)

contractName :: Contract -> String
contractName = cName

-- | Tipos dos parâmetros do construtor (vazio se não há construtor).
constructorParams :: Contract -> [Ty]
constructorParams (MkContract _ _ _ k _ _ _ _) = maybe [] (\(MkCtor ps _ _) -> map snd ps) k

constructorPayable :: Contract -> Bool
constructorPayable (MkContract _ _ _ k _ _ _ _) = maybe False (\(MkCtor _ _ p) -> p) k

-- | Se o contrato tem @receive@ (ADR 0019); ele é sempre @payable@.
receiveEntry :: Contract -> Bool
receiveEntry (MkContract _ _ _ _ _ _ rv _) = maybe False (const True) rv

-- | Os eventos declarados no contrato: o nome e os parâmetros, com o tipo e
-- se são @indexed@ (ADR 0014).
contractEvents :: Contract -> [(String, [(Ty, Bool)])]
contractEvents (MkContract _ _ _ _ evs _ _ _) = [(n, ps) | MkEvent n ps <- evs]

-- | A mutabilidade do @fallback@, se o contrato tem um.
fallbackEntry :: Contract -> Maybe Mutability
fallbackEntry (MkContract _ _ _ _ _ _ _ fb) = (\(MkFun _ _ _ _ m _) -> m) <$> fb
