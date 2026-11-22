(** Testes QuickChick das conjecturas sobre a semântica do M1. Rodados por
    [make -C coq qc] e no CI.

    O gerador produz contratos aleatórios do fragmento M1, dirigidos pelos
    tipos, para que boa parte passe no type checker; os que não passam são
    descartados ([==>]). Usa [uint8] para que estouros sejam frequentes.

    - [prop_safe]: segurança de tipos (T3, já provada em [TypeSafety.v]):
      um programa aceito pelo type checker nunca fica preso.
    - [prop_fuel_mono]: monotonicidade do fuel (conjectura, ainda sem prova):
      um resultado obtido com [n] de fuel se mantém com mais fuel.
    - [prop_checked]: aritmética checked nunca dá wrap. *)

From QuickChick Require Import QuickChick.
From Stdlib Require Import ZArith String List Bool.
From SolPbt Require Import Maps Syntax Values State Interp Typing Typecheck.
Import ListNotations.
Import QcNotation. Open Scope qc_scope. Open Scope Checker_scope.
Import MonadNotation.
Open Scope string_scope.

Definition u8 : ty := TUint 8.
Definition blk : block := mkBlock 1 1 0.

(** ** Gerador de expressões, dirigido pelo tipo *)

Definition lit8 : G expr :=
  z <- choose (0%Z, 255%Z) ;; ret (ELit u8 (VInt z)).

Definition vars_of (G0 : list (ident * ty)) (t : ty) : list expr :=
  map (fun p => EVar (fst p)) (filter (fun p => ty_eqb (snd p) t) G0).

Fixpoint gen_expr (G0 : list (ident * ty)) (u : bool) (calls : bool) (t : ty) (d : nat)
    : G expr :=
  let m := mode_of u in
  let leaves :=
    match t with
    | TBool =>
        app [ b <- arbitrary ;; ret (ELit TBool (VBool b)) ; ret (EState "flag") ]
            (map ret (vars_of G0 TBool))
    | TUint _ => app [ lit8 ; ret (EState "x") ] (map ret (vars_of G0 u8))
    | _ => [ ret (EEnv EvSender) ; z <- choose (0%Z, 3%Z) ;; ret (ELit TAddress (VInt z)) ]
    end in
  match d with
  | O => oneOf_ (ret (ELit TBool (VBool true))) leaves
  | S d' =>
    let sub := gen_expr G0 u calls in
    match t with
    | TBool =>
        freq_ (ret (ELit TBool (VBool true)))
          [ (3, oneOf_ (ret (ELit TBool (VBool true))) leaves)
          ; (2, op <- elems_ BLt [BLt; BLe; BGt; BGe; BEq; BNe] ;;
                e1 <- sub u8 d' ;; e2 <- sub u8 d' ;; ret (EBin op u8 m e1 e2))
          ; (1, e <- sub TBool d' ;; ret (EUn UNot e))
          ; (1, e1 <- sub TBool d' ;; e2 <- sub TBool d' ;; ret (EAnd e1 e2))
          ; (1, e1 <- sub TBool d' ;; e2 <- sub TBool d' ;; ret (EOr e1 e2))
          ; (1, k <- sub u8 d' ;;
                ret (EIndex (EIndex (EState "mm") (EEnv EvSender)) k)) ]
    | TUint _ =>
        freq_ lit8
          [ (3, oneOf_ lit8 leaves)
          ; (3, op <- elems_ BAdd [BAdd; BSub; BMul; BDiv; BMod] ;;
                e1 <- sub u8 d' ;; e2 <- sub u8 d' ;; ret (EBin op u8 m e1 e2))
          ; (1, k <- sub u8 d' ;; ret (EIndex (EState "m") k))
          ; (if calls then 1 else 0, a <- sub u8 d' ;; ret (ECall "g" [a])) ]
    | _ => oneOf_ (ret (EEnv EvSender)) leaves
    end
  end.

(** ** Gerador de comandos *)

Definition fresh_name (n : nat) : ident := "l" ++ show n.

Definition gen_target (G0 : list (ident * ty)) (u calls : bool) : G (expr * ty) :=
  oneOf_ (ret (EState "x", u8))
    (app [ ret (EState "x", u8) ; ret (EState "flag", TBool)
         ; k <- gen_expr G0 u false u8 1 ;; ret (EIndex (EState "m") k, u8) ]
         (map (fun p => ret (EVar (fst p), snd p)) G0)).

(** [d]: profundidade de aninhamento; [n]: contador para nomes novos;
    [len]: número de comandos do bloco. *)
Fixpoint gen_stmts (d : nat) (calls : bool)
    : list (ident * ty) -> bool -> nat -> nat -> G (list stmt) :=
  let nested : list (ident * ty) -> bool -> nat -> nat -> G (list stmt) :=
    match d with
    | O => fun _ _ _ _ => ret []
    | S d' => gen_stmts d' calls
    end in
  let w := match d with O => 0 | _ => 1 end in
  fix go (G0 : list (ident * ty)) (u : bool) (n len : nat) {struct len} : G (list stmt) :=
    match len with
    | O => ret []
    | S len' =>
      let e t := gen_expr G0 u calls t 2 in
      s <- freq_ (ret SBreak)
             [ (3, t <- elems_ u8 [u8; TBool] ;; i <- e t ;;
                   ret (SDecl t (fresh_name n) (Some i)))
             ; (4, tt <- gen_target G0 u calls ;; v <- e (snd tt) ;;
                   ret (SAssign (fst tt) v))
             ; (2, c <- e TBool ;; ret (SRequire c (MStr "req")))
             ; (1, c <- e TBool ;; ret (SAssert c))
             ; (1, v <- e u8 ;; ret (SReturn (Some v)))
             ; (if calls then 1 else 0, a <- e u8 ;; ret (SCall "g" [a]))
             ; (2 * w, c <- e TBool ;;
                       b1 <- nested G0 u (n * 10 + 1) 2 ;;
                       b2 <- nested G0 u (n * 10 + 2) 2 ;;
                       ret (SIf c (SBlock b1) (SBlock b2)))
             ; (w, c <- e TBool ;;
                   b <- nested G0 u (n * 10 + 3) 2 ;;
                   ret (SWhile c (SBlock b)))
             ; (if u then 0 else w, b <- nested G0 true (n * 10 + 4) 2 ;;
                                     ret (SUnchecked b)) ] ;;
      let G1 := match s with SDecl t x _ => (x, t) :: G0 | _ => G0 end in
      ss <- go G1 u (S n) len' ;;
      ret (s :: ss)
    end.

(** Contrato com estado fixo, uma função interna [g] (que pode recursar) e
    a função pública [f], chamada pela transação. Nomes de locais distintos
    entre as funções, para não violar R-SHADOW por acaso. *)
Definition gen_contract : G contract :=
  bg <- gen_stmts 1 true [("p", u8); ("q", u8)] false 1000 3 ;;
  bf <- gen_stmts 2 true [("a", u8); ("c", TBool); ("r", u8)] false 1 5 ;;
  ret (mkContract "QC"
    [ mkVar "x" u8 Public None
    ; mkVar "flag" TBool Internal None
    ; mkVar "m" (TMapping u8 u8) Public None
    ; mkVar "mm" (TMapping TAddress (TMapping u8 TBool)) Internal None ]
    [ mkFun "g" [("p", u8)] [("q", u8)] Internal Nonpayable bg
    ; mkFun "f" [("a", u8); ("c", TBool)] [("r", u8)] Public Nonpayable bf ]
    None).

#[local] Instance show_contract : Show contract :=
  {| show := fun c => "<contrato " ++ c_name c ++ ">" |}.

Definition deploy (P : program) (fuel : nat) : result (tx_result * state) :=
  interp_tx fuel P ZMap.empty (TxDeploy 1 100 "QC" [] blk).

Definition call_f (P : program) (fuel : nat) (sg : state) (a : Z) (c : bool)
    : result (tx_result * state) :=
  interp_tx fuel P sg (TxCall 1 100 "f" [VInt a; VBool c] blk).

Definition not_stuck {A : Type} (r : result A) : bool :=
  match r with Stuck => false | _ => true end.

(** ** T3: programas bem tipados nunca ficam presos *)

Definition prop_safe (C : contract) (a : Z) (c : bool) : Checker :=
  let P := [C] in
  typecheck P ==>
    (match deploy P 50 with
    | Ok (TxSuccess _, sg) =>
        collect (match call_f P 300 sg (a mod 256) c with
                 | Ok (TxSuccess _, _) => "sucesso"
                 | Ok (TxReverted _, _) => "revert"
                 | Ok (TxInvalid, _) => "inválida"
                 | OutOfFuel => "OutOfFuel"
                 | Stuck => "PRESO"
                 end)
          (not_stuck (call_f P 300 sg (a mod 256) c))
    | r => checker (not_stuck r)
    end).

QuickChick (forAll gen_contract (fun C => forAll arbitrary (fun a => forAll arbitrary
  (fun c => prop_safe C a c)))).

(** ** Conjectura: monotonicidade do fuel *)

Definition value_eqb (v1 v2 : value) : bool :=
  match v1, v2 with
  | VBool b1, VBool b2 => Bool.eqb b1 b2
  | VInt z1, VInt z2 => Z.eqb z1 z2
  | _, _ => false
  end.

Definition revdata_eqb (e1 e2 : revdata) : bool :=
  match e1, e2 with
  | RNone, RNone => true
  | RError s1, RError s2 => String.eqb s1 s2
  | RPanic c1, RPanic c2 => Z.eqb c1 c2
  | _, _ => false
  end.

Definition txres_eqb (r1 r2 : tx_result) : bool :=
  match r1, r2 with
  | TxSuccess vs1, TxSuccess vs2 =>
      (List.length vs1 =? List.length vs2)%nat && forallb (fun p => value_eqb (fst p) (snd p))
                                                   (combine vs1 vs2)
  | TxReverted e1, TxReverted e2 => revdata_eqb e1 e2
  | TxInvalid, TxInvalid => true
  | _, _ => false
  end.

(** Estados comparados pelo que se observa do storage do contrato. *)
Definition observe (sg : state) : list (option sval) :=
  app [ read_storage sg 100 "x" []; read_storage sg 100 "flag" [] ]
      (map (fun k => read_storage sg 100 "m" [SelKey k]) [0; 1; 2; 255]%Z).

Definition sval_eqb (o1 o2 : option sval) : bool :=
  match o1, o2 with
  | Some (SVal v1), Some (SVal v2) => value_eqb v1 v2
  | None, None => true
  | _, _ => false
  end.

Definition prop_fuel_mono (C : contract) (a : Z) (c : bool) (k : nat) : Checker :=
  let P := [C] in
  typecheck P ==>
    (match deploy P 50 with
    | Ok (TxSuccess _, sg) =>
        let n := 40%nat in
        match call_f P n sg (a mod 256) c, call_f P (n + k) sg (a mod 256) c with
        | Ok (r1, s1), Ok (r2, s2) =>
            checker (txres_eqb r1 r2 && forallb (fun p => sval_eqb (fst p) (snd p))
                                           (combine (observe s1) (observe s2)))
        | Ok _, _ => checker false
        | _, _ => checker true
        end
    | _ => checker true
    end).

QuickChick (forAll gen_contract (fun C => forAll arbitrary (fun a => forAll arbitrary
  (fun c => forAll (choose (0%nat, 500%nat)) (fun k => prop_fuel_mono C a c k))))).

(** ** Aritmética checked nunca dá wrap *)

Definition prop_checked (op : binop) (z1 z2 : Z) : bool :=
  let a := Z.modulo z1 256 in
  let b := Z.modulo z2 256 in
  match eval_binop op u8 Chk (VInt a) (VInt b) with
  | Some (XOk (VInt r)) =>
      Z.leb 0 r && Z.ltb r 256 &&
      match op with
      | BAdd => Z.eqb r (a + b)
      | BSub => Z.eqb r (a - b)
      | BMul => Z.eqb r (a * b)
      | BDiv => Z.eqb r (Z.quot a b)
      | BMod => Z.eqb r (Z.rem a b)
      | _ => true
      end
  | Some (XRev (RPanic code)) => Z.eqb code panic_overflow || Z.eqb code panic_div
  | _ => false
  end.

Definition gen_z : G Z := choose ((-1000)%Z, 100000%Z).

#[local] Instance show_binop : Show binop :=
  {| show := fun op => match op with
                       | BAdd => "+" | BSub => "-" | BMul => "*" | BDiv => "/" | BMod => "%"
                       | _ => "cmp"
                       end |}.

QuickChick (forAll (elems_ BAdd [BAdd; BSub; BMul; BDiv; BMod]) (fun op =>
  forAll gen_z (fun z1 => forAll gen_z (fun z2 => prop_checked op z1 z2)))).
