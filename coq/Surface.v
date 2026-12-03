(** * Surface — sintaxe concreta abstrata do MiniSol

    A entrada da elaboração (ADR 0010): a árvore que o parser (F7) e a EDSL
    (F5) produzem, antes da tipagem. Em relação à forma anotada de
    [Syntax.v]:
    - literais numéricos não têm tipo: [SxNum z] é decimal e [SxHex z d] é
      hexadecimal com [d] dígitos;
    - operadores não têm tipo nem modo (o modo vem do bloco [unchecked]);
    - não há conversões implícitas, e [SxConv] é só a conversão explícita;
    - nomes não estão resolvidos ([SxName] é local ou variável de estado);
    - [m[k]] é o mesmo construtor para mapeamentos e [bytesM];
    - [lv op= e] é um comando ([SsOpAssign]); [lv++] e [lv--] chegam como
      [lv += 1] e [lv -= 1].

    - os tipos podem nomear structs e enums declarados no contrato
      ([SyNamed]); campos são acessados pelo nome e membros de enum por
      [E.V].

    - [SyMem t] marca uma local, um parâmetro ou um retorno em [memory]; um
      tipo referência sem marcador é um ponteiro de storage. O construtor de
      struct [S(e1, ..., en)] chega como uma chamada ([SxCall]) com o nome
      da struct.

    - eventos e erros customizados são declarados no contrato; [emit],
      [revert E(...)] e [require(c, E(...))] são comandos próprios.

    - variáveis de estado podem ser [constant] ou [immutable] ([sv_kind]).

    - modificadores são declarados no contrato ([sc_mods]) e aplicados a
      funções e ao construtor ([sf_mods], [sk_mods]); o [_] é
      [SsPlaceholder].

    - [address payable] é [SyAddrPay] e [payable(e)] é [SxPayable];
      [address(this)] chega como [SxEnv EvThis]; [e.balance] é
      [SxBalance]; o construtor pode ser [payable] ([sk_payable]).

    - tipos de contrato são [SyNamed D], com [D] um contrato ou uma interface
      do programa; uma interface é um [scontract] com [sc_iface] e só
      funções [external] sem corpo; [this] é [SxThis]; [D(a)] é
      [SxConv (SyNamed D) a]; a chamada externa é [SxExt] (expressão) ou
      [SsExt] (comando).

    - [receive] e [fallback] são declarações de função ([sc_receive],
      [sc_fallback]); a chamada de baixo nível é [SsLow] e [try] é [SsTry]
      (ADR 0019).

    - [keccak256(abi.encode(...))] e [keccak256(abi.encodePacked(...))] são
      [SxKeccak] (ADR 0026); [keccak256], [abi.encode] e
      [abi.encodePacked] não têm outra forma.

    - [string] é [SyString] (F13a, ADR 0031): [SyMem SyString] numa local,
      num parâmetro ou num retorno, e [SyString] numa variável de estado, num
      campo ou num elemento; [SxStr s] é um literal, já com os escapes
      resolvidos em bytes (UTF-8). As mensagens de [require] e [revert] são
      expressões, e a cláusula [catch Error(string memory x)] pode ligar
      [x].

    - tuplas (F13b, ADR 0032): a declaração e a atribuição com
      desestruturação ([SsDeclTup], [SsAssignTup]) e o [return] de tupla
      ([SsReturnTup]); o lado direito é uma chamada ou uma tupla ([stup]).

    - declarações de nível de arquivo e nomes qualificados (F13c,
      ADR 0033): o programa ([sprogram]) tem structs, enums, eventos e erros
      de nível de arquivo além dos contratos, e uma interface pode declarar
      structs, enums, eventos e erros. Um nome qualificado [D.T] é um
      identificador com ponto, nos mesmos construtores dos nomes simples:
      [SyNamed "D.S"], [SxEnumVal "D.E" v], o construtor [SxCall "D.S" args]
      e [SsEmit "D.Ev" args]. Identificadores do Solidity não têm ponto.

    - tamanho de array dado por uma expressão constante (F13d, ADR 0034):
      [SyArrayC t l], com [l : slen]; a elaboração o avalia.

    O fragmento é o da forma anotada (M1, os incrementos 1, 3a, 3b, 3c, 4, 5,
    6, 7, 8a e 8b da F3b, a F11a e a F13). Unidades, escapes e [uint]/[int] sem largura são resolvidos pelo
    parser. Parâmetros e retornos sem nome usam o nome vazio; a elaboração
    lhes dá nomes ocultos. *)

From Stdlib Require Import ZArith String List.
From SolPbt Require Import Syntax.
Import ListNotations.

(** ** Tipos *)

(** O tamanho de um array fixo dado por uma expressão constante (F13d,
    ADR 0034): literais inteiros, constantes do contrato e operadores, como
    no solc ("integer literal or constant expression"). Um tamanho que é só
    um literal é [SyArray t n]. *)
Inductive slen : Type :=
| LNum (z : Z)                           (** literal decimal *)
| LHex (z : Z) (d : Z)                   (** literal hexadecimal com [d] dígitos *)
| LName (x : ident)                      (** uma constante *)
| LUn (op : unop) (l : slen)
| LBin (op : binop) (l1 l2 : slen).

Inductive sty : Type :=
| SyBool
| SyUint (n : Z)
| SyInt (n : Z)
| SyBytes (m : Z)
| SyAddress
| SyAddrPay                              (** [address payable] *)
| SyMapping (k v : sty)
| SyNamed (x : ident)                    (** struct, enum, contrato ou interface; [D.T] qualificado *)
| SyArray (t : sty) (n : Z)
| SyDArray (t : sty)
| SyMem (t : sty)                        (** [t memory] *)
| SyString                               (** [string] (ADR 0031) *)
| SyArrayC (t : sty) (l : slen).         (** [t[l]] com [l] uma expressão constante (F13d) *)

(** ** Expressões *)

Inductive sexpr : Type :=
| SxBool (b : bool)
| SxNum (z : Z)                          (** literal decimal *)
| SxHex (z : Z) (d : Z)                  (** literal hexadecimal com [d] dígitos *)
| SxName (x : ident)                     (** local ou variável de estado *)
| SxEnv (a : env_var)
| SxUn (op : unop) (e : sexpr)
| SxBin (op : binop) (e1 e2 : sexpr)
| SxAnd (e1 e2 : sexpr)
| SxOr (e1 e2 : sexpr)
| SxCond (e0 e1 e2 : sexpr)
| SxIndex (e1 e2 : sexpr)                (** mapeamento ou [bytesM] *)
| SxConv (t : sty) (e : sexpr)           (** conversão explícita [T(e)] *)
| SxMin (t : sty)                        (** [type(T).min] *)
| SxMax (t : sty)                        (** [type(T).max] *)
| SxField (e : sexpr) (fl : ident)       (** [e.fl] *)
| SxEnumVal (en v : ident)               (** [E.V] *)
| SxLength (e : sexpr)                   (** [e.length] de um array *)
| SxCall (f : ident) (args : list sexpr)  (** chamada interna ou construtor de struct *)
| SxNew (t : sty) (e : sexpr)            (** [new t[](e)] *)
| SxConst (x : ident) (t : sty) (e : sexpr)
    (** a constante [x : t] substituída pela sua expressão [e], com as
        constantes de [e] já substituídas; só a elaboração produz este
        construtor (ADR 0015) *)
| SxPayable (e : sexpr)                  (** [payable(e)] *)
| SxBalance (e : sexpr)                  (** [e.balance] *)
| SxThis                                 (** [this], de tipo [contract C] (ADR 0018) *)
| SxExt (e0 : sexpr) (f : ident) (ev : option sexpr) (args : list sexpr)
    (** [e0.f{value: ev}(args)]: chamada externa *)
| SxKeccak (packed : bool) (args : list sexpr)
    (** [keccak256(abi.encode(args))] ou, com [packed],
        [keccak256(abi.encodePacked(args))] (ADR 0026) *)
| SxStr (s : string).                    (** literal de string (ADR 0031) *)

(** ** Comandos *)

(** O lado direito de uma desestruturação (F13b, ADR 0032): uma chamada
    (interna ou externa) com vários retornos, ou uma tupla [(e1, ..., en)]. *)
Inductive stup : Type :=
| TuCall (e : sexpr)
| TuList (es : list sexpr).

Inductive sstmt : Type :=
| SsDecl (t : sty) (x : ident) (init : option sexpr)
| SsAssign (lv e : sexpr)
| SsOpAssign (op : binop) (lv e : sexpr)   (** [lv op= e] *)
| SsCall (f : ident) (args : list sexpr)
| SsBlock (ss : list sstmt)
| SsUnchecked (ss : list sstmt)
| SsIf (e : sexpr) (s1 s2 : sstmt)
| SsWhile (e : sexpr) (s : sstmt)
| SsBreak
| SsContinue
| SsReturn (e : option sexpr)
| SsRequire (e : sexpr) (m : option sexpr)
| SsRevert (m : option sexpr)
| SsAssert (e : sexpr)
| SsDelete (lv : sexpr)
| SsPush (lv : sexpr) (e : option sexpr)
| SsPop (lv : sexpr)
| SsEmit (ev : ident) (args : list sexpr)
| SsRevertErr (er : ident) (args : list sexpr)
| SsRequireErr (e : sexpr) (er : ident) (args : list sexpr)
| SsPlaceholder                            (** [_], no corpo de um modificador *)
| SsMod (ps : list (ident * sty)) (args : list sexpr) (body : list sstmt)
    (** instância de modificador com o [_] já substituído; só a elaboração
        produz este construtor e o seguinte (ADR 0016) *)
| SsPlace (ss : list sstmt)                (** o [_] substituído pelo restante da cadeia *)
| SsExt (e0 : sexpr) (f : ident) (ev : option sexpr) (args : list sexpr)
    (** chamada externa como comando *)
| SsLow (k : ltarget) (ea : sexpr) (ev : option sexpr)
    (** [ea.call{value: ev}("")], com o resultado descartado, numa local nova
        ou numa local existente (ADR 0019) *)
| SsTry (e0 : sexpr) (f : ident) (ev : option sexpr) (args : list sexpr)
    (rets : list (option ident * sty)) (body : list sstmt)
    (cerr : option (option ident * list sstmt))
    (cpanic : option (option ident * list sstmt)) (call : option (list sstmt))
    (** [try] com [returns], cláusulas [Error], [Panic] e geral *)
| SsDeclTup (ds : list (option (ident * sty))) (src : stup)
    (** [(T1 x1, , T3 x3) = src]: declaração com desestruturação; [None] é um
        componente omitido (F13b) *)
| SsAssignTup (xs : list (option ident)) (src : stup)
    (** [(x1, , x3) = src]: atribuição com desestruturação; os alvos são nomes
        distintos de variáveis (R-TUPLE) *)
| SsReturnTup (es : list sexpr).
    (** [return (e1, ..., en)]; [return f()] com vários retornos é
        [SsReturn] *)

(** ** Declarações *)

Record sstruct_decl : Type := mkSStruct {
  st_name : ident;
  st_fields : list (ident * sty)
}.

Record senum_decl : Type := mkSEnum {
  en_name : ident;
  en_members : list ident
}.

(** Tipo de variável de estado: comum, [constant] ou [immutable]. *)
Inductive vkind : Type := VkVar | VkConst | VkImmut.

Record svar_decl : Type := mkSVar {
  sv_name : ident;
  sv_type : sty;
  sv_vis : visibility;
  sv_init : option sexpr;
  sv_kind : vkind
}.

(** Aplicação de um modificador: o nome e os argumentos. *)
Definition smod_inv : Type := ident * list sexpr.

Record sfun_decl : Type := mkSFun {
  sf_name : ident;
  sf_params : list (ident * sty);
  sf_rets : list (ident * sty);
  sf_vis : visibility;
  sf_mut : mutability;
  sf_body : list sstmt;
  sf_mods : list smod_inv              (** modificadores, na ordem de aplicação *)
}.

Record sctor_decl : Type := mkSCtor {
  sk_params : list (ident * sty);
  sk_body : list sstmt;
  sk_mods : list smod_inv;
  sk_payable : bool
}.

(** Modificador: parâmetros e corpo, com exatamente um [_]. *)
Record smod_decl : Type := mkSMod {
  smd_name : ident;
  smd_params : list (ident * sty);
  smd_body : list sstmt
}.

(** Eventos e erros: os parâmetros não indicam localização (ADR 0014). *)
Record sevent_decl : Type := mkSEvent {
  sev_name : ident;
  sev_params : list (sty * bool)       (** tipo e [indexed] *)
}.

Record serror_decl : Type := mkSError {
  ser_name : ident;
  ser_params : list sty
}.

Record scontract : Type := mkSContract {
  sc_name : ident;
  sc_structs : list sstruct_decl;
  sc_enums : list senum_decl;
  sc_vars : list svar_decl;
  sc_funs : list sfun_decl;
  sc_ctor : option sctor_decl;
  sc_events : list sevent_decl;
  sc_errors : list serror_decl;
  sc_mods : list smod_decl;
  sc_iface : bool;                     (** [interface]: só assinaturas [external] (ADR 0018) *)
  sc_receive : option sfun_decl;       (** [receive], [fallback] (ADR 0019) *)
  sc_fallback : option sfun_decl
}.

(** O programa (F13c, ADR 0033): as declarações de nível de arquivo de
    structs, enums, eventos e erros, e os contratos e interfaces. *)
Record sprogram : Type := mkSProgram {
  sp_structs : list sstruct_decl;
  sp_enums : list senum_decl;
  sp_events : list sevent_decl;
  sp_errors : list serror_decl;
  sp_contracts : list scontract
}.

(** ** Princípios de indução *)

Section SexprInd.
  Variable P : sexpr -> Prop.
  Hypothesis HBool : forall b, P (SxBool b).
  Hypothesis HNum : forall z, P (SxNum z).
  Hypothesis HHex : forall z d, P (SxHex z d).
  Hypothesis HName : forall x, P (SxName x).
  Hypothesis HEnv : forall a, P (SxEnv a).
  Hypothesis HUn : forall op e, P e -> P (SxUn op e).
  Hypothesis HBin : forall op e1 e2, P e1 -> P e2 -> P (SxBin op e1 e2).
  Hypothesis HAnd : forall e1 e2, P e1 -> P e2 -> P (SxAnd e1 e2).
  Hypothesis HOr : forall e1 e2, P e1 -> P e2 -> P (SxOr e1 e2).
  Hypothesis HCond : forall e0 e1 e2, P e0 -> P e1 -> P e2 -> P (SxCond e0 e1 e2).
  Hypothesis HIndex : forall e1 e2, P e1 -> P e2 -> P (SxIndex e1 e2).
  Hypothesis HConv : forall t e, P e -> P (SxConv t e).
  Hypothesis HMin : forall t, P (SxMin t).
  Hypothesis HMax : forall t, P (SxMax t).
  Hypothesis HField : forall e fl, P e -> P (SxField e fl).
  Hypothesis HEnumVal : forall en v, P (SxEnumVal en v).
  Hypothesis HLength : forall e, P e -> P (SxLength e).
  Hypothesis HCall : forall f args, Forall P args -> P (SxCall f args).
  Hypothesis HNew : forall t e, P e -> P (SxNew t e).
  Hypothesis HConst : forall x t e, P e -> P (SxConst x t e).
  Hypothesis HPayable : forall e, P e -> P (SxPayable e).
  Hypothesis HBalance : forall e, P e -> P (SxBalance e).
  Hypothesis HThis : P SxThis.
  Hypothesis HExt : forall e0 f ev args, P e0 -> (forall e, ev = Some e -> P e) ->
    Forall P args -> P (SxExt e0 f ev args).
  Hypothesis HKeccak : forall p args, Forall P args -> P (SxKeccak p args).
  Hypothesis HStr : forall s, P (SxStr s).

  Fixpoint sexpr_ind' (e : sexpr) : P e :=
    match e with
    | SxBool b => HBool b
    | SxNum z => HNum z
    | SxHex z d => HHex z d
    | SxName x => HName x
    | SxEnv a => HEnv a
    | SxUn op e1 => HUn op e1 (sexpr_ind' e1)
    | SxBin op e1 e2 => HBin op e1 e2 (sexpr_ind' e1) (sexpr_ind' e2)
    | SxAnd e1 e2 => HAnd e1 e2 (sexpr_ind' e1) (sexpr_ind' e2)
    | SxOr e1 e2 => HOr e1 e2 (sexpr_ind' e1) (sexpr_ind' e2)
    | SxCond e0 e1 e2 => HCond e0 e1 e2 (sexpr_ind' e0) (sexpr_ind' e1) (sexpr_ind' e2)
    | SxIndex e1 e2 => HIndex e1 e2 (sexpr_ind' e1) (sexpr_ind' e2)
    | SxConv t e1 => HConv t e1 (sexpr_ind' e1)
    | SxMin t => HMin t
    | SxMax t => HMax t
    | SxField e1 fl => HField e1 fl (sexpr_ind' e1)
    | SxEnumVal en v => HEnumVal en v
    | SxLength e1 => HLength e1 (sexpr_ind' e1)
    | SxCall f args =>
        HCall f args
          ((fix go (l : list sexpr) : Forall P l :=
              match l with
              | [] => Forall_nil P
              | a :: l' => Forall_cons a (sexpr_ind' a) (go l')
              end) args)
    | SxNew t e1 => HNew t e1 (sexpr_ind' e1)
    | SxConst x t e1 => HConst x t e1 (sexpr_ind' e1)
    | SxPayable e1 => HPayable e1 (sexpr_ind' e1)
    | SxBalance e1 => HBalance e1 (sexpr_ind' e1)
    | SxThis => HThis
    | SxExt e0 f ev args =>
        HExt e0 f ev args (sexpr_ind' e0)
          (match ev as o return (forall e, o = Some e -> P e) with
           | Some e1 => fun e H => match H in _ = o return match o with Some e' => P e' | None => True end with
                                   | eq_refl => sexpr_ind' e1 end
           | None => fun e H => match H with end
           end)
          ((fix go (l : list sexpr) : Forall P l :=
              match l with
              | [] => Forall_nil P
              | a :: l' => Forall_cons a (sexpr_ind' a) (go l')
              end) args)
    | SxKeccak p args =>
        HKeccak p args
          ((fix go (l : list sexpr) : Forall P l :=
              match l with
              | [] => Forall_nil P
              | a :: l' => Forall_cons a (sexpr_ind' a) (go l')
              end) args)
    | SxStr s => HStr s
    end.
End SexprInd.

Section SstmtInd.
  Variable P : sstmt -> Prop.
  Hypothesis HDecl : forall t x init, P (SsDecl t x init).
  Hypothesis HAssign : forall lv e, P (SsAssign lv e).
  Hypothesis HOpAssign : forall op lv e, P (SsOpAssign op lv e).
  Hypothesis HCall : forall f args, P (SsCall f args).
  Hypothesis HBlock : forall ss, Forall P ss -> P (SsBlock ss).
  Hypothesis HUnchecked : forall ss, Forall P ss -> P (SsUnchecked ss).
  Hypothesis HIf : forall e s1 s2, P s1 -> P s2 -> P (SsIf e s1 s2).
  Hypothesis HWhile : forall e s, P s -> P (SsWhile e s).
  Hypothesis HBreak : P SsBreak.
  Hypothesis HContinue : P SsContinue.
  Hypothesis HReturn : forall e, P (SsReturn e).
  Hypothesis HRequire : forall e m, P (SsRequire e m).
  Hypothesis HRevert : forall m, P (SsRevert m).
  Hypothesis HAssert : forall e, P (SsAssert e).
  Hypothesis HDelete : forall lv, P (SsDelete lv).
  Hypothesis HPush : forall lv e, P (SsPush lv e).
  Hypothesis HPop : forall lv, P (SsPop lv).
  Hypothesis HEmit : forall ev args, P (SsEmit ev args).
  Hypothesis HRevertErr : forall er args, P (SsRevertErr er args).
  Hypothesis HRequireErr : forall e er args, P (SsRequireErr e er args).
  Hypothesis HPlaceholder : P SsPlaceholder.
  Hypothesis HMod : forall ps args body, Forall P body -> P (SsMod ps args body).
  Hypothesis HPlace : forall ss, Forall P ss -> P (SsPlace ss).
  Hypothesis HExt : forall e0 f ev args, P (SsExt e0 f ev args).
  Hypothesis HLow : forall kt ea ev, P (SsLow kt ea ev).
  Hypothesis HTry : forall e0 f ev args rets body cerr cpanic call,
    Forall P body ->
    (forall x b, cerr = Some (x, b) -> Forall P b) ->
    (forall x b, cpanic = Some (x, b) -> Forall P b) ->
    (forall b, call = Some b -> Forall P b) ->
    P (SsTry e0 f ev args rets body cerr cpanic call).
  Hypothesis HDeclTup : forall ds src, P (SsDeclTup ds src).
  Hypothesis HAssignTup : forall xs src, P (SsAssignTup xs src).
  Hypothesis HReturnTup : forall es, P (SsReturnTup es).

  Fixpoint sstmt_ind' (s : sstmt) : P s :=
    let fix go (l : list sstmt) : Forall P l :=
      match l with
      | [] => Forall_nil P
      | a :: l' => Forall_cons a (sstmt_ind' a) (go l')
      end in
    match s with
    | SsDecl t x init => HDecl t x init
    | SsAssign lv e => HAssign lv e
    | SsOpAssign op lv e => HOpAssign op lv e
    | SsCall f args => HCall f args
    | SsBlock ss => HBlock ss (go ss)
    | SsUnchecked ss => HUnchecked ss (go ss)
    | SsIf e s1 s2 => HIf e s1 s2 (sstmt_ind' s1) (sstmt_ind' s2)
    | SsWhile e s1 => HWhile e s1 (sstmt_ind' s1)
    | SsBreak => HBreak
    | SsContinue => HContinue
    | SsReturn e => HReturn e
    | SsRequire e m => HRequire e m
    | SsRevert m => HRevert m
    | SsAssert e => HAssert e
    | SsDelete lv => HDelete lv
    | SsPush lv e => HPush lv e
    | SsPop lv => HPop lv
    | SsEmit ev args => HEmit ev args
    | SsRevertErr er args => HRevertErr er args
    | SsRequireErr e er args => HRequireErr e er args
    | SsPlaceholder => HPlaceholder
    | SsMod ps args body => HMod ps args body (go body)
    | SsPlace ss => HPlace ss (go ss)
    | SsExt e0 f ev args => HExt e0 f ev args
    | SsLow kt ea ev => HLow kt ea ev
    | SsTry e0 f ev args rets body cerr cpanic call =>
        HTry e0 f ev args rets body cerr cpanic call (go body)
          (match cerr as o return (forall x b, o = Some (x, b) -> Forall P b) with
           | Some (x0, b0) => fun x b H =>
               match H in _ = o return match o with Some (_, b') => Forall P b' | None => True end with
               | eq_refl => go b0 end
           | None => fun x b H => match H with end
           end)
          (match cpanic as o return (forall x b, o = Some (x, b) -> Forall P b) with
           | Some (x0, b0) => fun x b H =>
               match H in _ = o return match o with Some (_, b') => Forall P b' | None => True end with
               | eq_refl => go b0 end
           | None => fun x b H => match H with end
           end)
          (match call as o return (forall b, o = Some b -> Forall P b) with
           | Some b0 => fun b H => match H in _ = o return match o with Some b' => Forall P b' | None => True end with
                                   | eq_refl => go b0 end
           | None => fun b H => match H with end
           end)
    | SsDeclTup ds src => HDeclTup ds src
    | SsAssignTup xs src => HAssignTup xs src
    | SsReturnTup es => HReturnTup es
    end.
End SstmtInd.
