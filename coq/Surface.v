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

    O fragmento é o da forma anotada (M1 e o incremento 1 da F3b). Ficam de
    fora [b.length] de [bytesM], que a forma anotada não representa (o solc
    avalia [b]), e strings literais fora das mensagens de [require] e
    [revert]. Unidades, escapes e [uint]/[int] sem largura são resolvidos pelo
    parser. Retornos sem nome usam o nome vazio, como na forma anotada. *)

From Stdlib Require Import ZArith String List.
From SolPbt Require Import Syntax.
Import ListNotations.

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
| SxConv (t : ty) (e : sexpr)            (** conversão explícita [T(e)] *)
| SxMin (t : ty)                         (** [type(T).min] *)
| SxMax (t : ty)                         (** [type(T).max] *)
| SxCall (f : ident) (args : list sexpr).

(** ** Comandos *)

Inductive sstmt : Type :=
| SsDecl (t : ty) (x : ident) (init : option sexpr)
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
| SsRequire (e : sexpr) (m : rmsg)
| SsRevert (m : rmsg)
| SsAssert (e : sexpr).

(** ** Declarações *)

Record svar_decl : Type := mkSVar {
  sv_name : ident;
  sv_type : ty;
  sv_vis : visibility;
  sv_init : option sexpr
}.

Record sfun_decl : Type := mkSFun {
  sf_name : ident;
  sf_params : list (ident * ty);
  sf_rets : list (ident * ty);
  sf_vis : visibility;
  sf_mut : mutability;
  sf_body : list sstmt
}.

Record sctor_decl : Type := mkSCtor {
  sk_params : list (ident * ty);
  sk_body : list sstmt
}.

Record scontract : Type := mkSContract {
  sc_name : ident;
  sc_vars : list svar_decl;
  sc_funs : list sfun_decl;
  sc_ctor : option sctor_decl
}.

Definition sprogram : Type := list scontract.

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
  Hypothesis HCall : forall f args, Forall P args -> P (SxCall f args).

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
    | SxCall f args =>
        HCall f args
          ((fix go (l : list sexpr) : Forall P l :=
              match l with
              | [] => Forall_nil P
              | a :: l' => Forall_cons a (sexpr_ind' a) (go l')
              end) args)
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
    end.
End SstmtInd.
