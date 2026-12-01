(** Testes QuickChick das conjecturas sobre a semântica. Rodados por
    [make -C coq qc] e no CI.

    O gerador produz contratos aleatórios do fragmento formalizado (M1 e o
    primeiro incremento da F3b), dirigidos pelos tipos, para que boa parte
    passe no type checker; os que não passam são descartados ([==>]). Usa
    [uint8], [int8], [bytes1] e [bytes2] para que estouros e truncamentos
    sejam frequentes.

    - [prop_safe]: segurança de tipos (T3, já provada em [TypeSafety.v]):
      um programa aceito pelo type checker nunca fica preso.
    - [prop_fuel_mono]: monotonicidade do fuel (conjectura, ainda sem prova):
      um resultado obtido com [n] de fuel se mantém com mais fuel.
    - [prop_checked]: aritmética checked nunca dá wrap.

    Desde o incremento 8a da F3b (ADR 0018), o contrato tem uma função
    [payable] [h] chamada por [this.h(...)]. Dentro de expressões, a
    mutabilidade anotada é [view]: a chamada é estática, e as escritas de [h]
    revertem (uma chamada com efeito quase sempre viola R-EFFECTS). Como
    comando, ela é sorteada entre [view], [nonpayable] e [payable] com valor
    (o contrato paga a si mesmo). [h] pode chamar a si mesma (reentrância).

    Desde o incremento 8b (ADR 0019): metade dos contratos tem [receive] e
    metade [fallback]; os comandos incluem a chamada de baixo nível a si mesmo
    (que executa [receive] ou [fallback], ou falha) e [try this.h(...)] com o
    retorno ligado e cláusulas [Panic(x)] e geral. *)

From QuickChick Require Import QuickChick.
From Stdlib Require Import ZArith String List Bool.
From SolPbt Require Import Maps Syntax Values State Interp Typing Typecheck.
Import ListNotations.
Import QcNotation. Open Scope qc_scope. Open Scope Checker_scope.
Import MonadNotation.
Open Scope string_scope.

Definition u8 : ty := TUint 8.
Definition i8 : ty := TInt 8.
Definition b1 : ty := TBytes 1.
Definition b2 : ty := TBytes 2.
Definition u256 : ty := TUint 256.
Definition blk : block := mkBlock 1 1 0.

(** [this], de tipo [contract QC]. *)
Definition this_e : expr := EConv TAddress (TContract "QC") (EEnv EvThis).

(** [this.h(a)] com a mutabilidade anotada [m]; com [payable], envia 1 wei. *)
Definition ext_h (m : mutability) (a : expr) : expr :=
  EExt this_e "h" [TUint 8] [TUint 8] m
    (match m with Payable => Some (ELit (TUint 256) (VInt 1)) | _ => None end) [a].

Definition gen_mut : G mutability := elems_ View [View; Nonpayable; Payable].

(** ** Gerador de expressões, dirigido pelo tipo *)

Definition lit_of (t : ty) : G expr :=
  match t with
  | TInt _ => z <- choose ((-128)%Z, 127%Z) ;; ret (ELit t (VInt z))
  | TBytes 2 => z <- choose (0%Z, 65535%Z) ;; ret (ELit t (VInt z))
  | _ => z <- choose (0%Z, 255%Z) ;; ret (ELit t (VInt z))
  end.

Definition lit8 : G expr := lit_of u8.

Definition vars_of (G0 : list (ident * ty)) (t : ty) : list expr :=
  map (fun p => EVar (fst p)) (filter (fun p => ty_eqb (snd p) t) G0).

(** Variável de estado de cada tipo numérico. *)
Definition state_of (t : ty) : list expr :=
  match t with
  | TUint 8 => [EState "x"]
  | TInt 8 => [EState "y"]
  | TBytes 2 => [EState "bb"]
  | _ => []
  end.

Fixpoint gen_expr (G0 : list (ident * ty)) (u : bool) (calls : bool) (t : ty) (d : nat)
    : G expr :=
  let m := mode_of u in
  let leaves :=
    match t with
    | TBool =>
        app [ b <- arbitrary ;; ret (ELit TBool (VBool b)) ; ret (EState "flag") ]
            (map ret (vars_of G0 TBool))
    | TAddress => [ ret (EEnv EvSender) ; ret (EEnv EvThis)
                  ; z <- choose (0%Z, 3%Z) ;; ret (ELit TAddress (VInt z)) ]
    | TUint 8 =>
        (** [msg.value] e saldos (ADR 0017), convertidos para [uint8]. *)
        app [ lit_of t
            ; ret (EConv (TUint 256) t (EEnv EvValue))
            ; ret (EConv (TUint 256) t (EBalance (EEnv EvThis)))
            ; ret (EConv (TUint 256) t (EBalance (EEnv EvSender))) ]
            (app (map ret (state_of t)) (map ret (vars_of G0 t)))
    | _ => app (lit_of t :: map ret (state_of t)) (map ret (vars_of G0 t))
    end in
  match d with
  | O => oneOf_ (lit_of t) leaves
  | S d' =>
    let sub := gen_expr G0 u calls in
    let cond := (1, c <- sub TBool d' ;; e1 <- sub t d' ;; e2 <- sub t d' ;;
                    ret (ECond c e1 e2)) in
    let shift := (1, op <- elems_ BShl [BShl; BShr] ;; e1 <- sub t d' ;; e2 <- sub u8 d' ;;
                     ret (EBin op t m e1 e2)) in
    let bitw := (1, op <- elems_ BBitAnd [BBitAnd; BBitOr; BBitXor] ;;
                    e1 <- sub t d' ;; e2 <- sub t d' ;; ret (EBin op t m e1 e2)) in
    let bnot := (1, e <- sub t d' ;; ret (EUn UBitNot t m e)) in
    match t with
    | TBool =>
        freq_ (ret (ELit TBool (VBool true)))
          [ (3, oneOf_ (ret (ELit TBool (VBool true))) leaves)
          ; (2, ct <- elems_ u8 [u8; i8; b2] ;;
                op <- elems_ BLt [BLt; BLe; BGt; BGe; BEq; BNe] ;;
                e1 <- sub ct d' ;; e2 <- sub ct d' ;; ret (EBin op ct m e1 e2))
          ; (1, e <- sub TBool d' ;; ret (EUn UNot TBool m e))
          ; (1, e1 <- sub TBool d' ;; e2 <- sub TBool d' ;; ret (EAnd e1 e2))
          ; (1, e1 <- sub TBool d' ;; e2 <- sub TBool d' ;; ret (EOr e1 e2))
          ; (1, k <- sub u8 d' ;;
                ret (EIndex (EIndex (EState "mm") (EEnv EvSender)) k))
          ; cond ]
    | TUint _ | TInt _ =>
        let other := if is_signed t then u8 else i8 in
        freq_ (lit_of t)
          [ (3, oneOf_ (lit_of t) leaves)
          ; (3, op <- elems_ BAdd [BAdd; BSub; BMul; BDiv; BMod] ;;
                e1 <- sub t d' ;; e2 <- sub t d' ;; ret (EBin op t m e1 e2))
          ; (1, e1 <- sub t d' ;; e2 <- sub u8 d' ;; ret (EBin BExp t m e1 e2))
          ; shift ; bitw ; bnot
          ; (if is_signed t then 1 else 0, e <- sub t d' ;; ret (EUn UNeg t m e))
          ; (1, e <- sub other d' ;; ret (EConv other t e))
          ; (if is_signed t then 0 else 1, e <- sub b1 d' ;; ret (EConv b1 t e))
          ; (if is_signed t then 0 else 1, k <- sub u8 d' ;; ret (EIndex (EState "m") k))
          ; (if calls && negb (is_signed t) then 1 else 0,
             a <- sub u8 d' ;; ret (ECall "g" [a]))
          ; (if calls && negb (is_signed t) then 1 else 0,
             a <- sub u8 d' ;; ret (ext_h View a))
          ; cond ]
    | TBytes 1 =>
        freq_ (lit_of t)
          [ (2, oneOf_ (lit_of t) leaves)
          ; (2, e <- sub b2 d' ;; i <- sub u8 d' ;; ret (EByteAt 2 e (EConv u8 u256 i)))
            (** Um byte de [keccak256(abi.encode*(...))] (ADR 0026). *)
          ; (1, p <- arbitrary ;; a <- sub u8 d' ;; b <- sub i8 d' ;; c <- sub b2 d' ;;
                i <- sub u8 d' ;;
                ret (EByteAt 32 (EKeccak p [u8; i8; b2] [a; b; c]) (EConv u8 u256 i)))
          ; (1, e <- sub u8 d' ;; ret (EConv u8 b1 e))
          ; (1, e <- sub b2 d' ;; ret (EConv b2 b1 e))
          ; shift ; bitw ; bnot ; cond ]
    | TBytes _ =>
        freq_ (lit_of t)
          [ (3, oneOf_ (lit_of t) leaves)
          ; (1, e <- sub b1 d' ;; ret (EConv b1 t e))
          ; shift ; bitw ; bnot ; cond ]
    | _ => oneOf_ (ret (EEnv EvSender)) leaves
    end
  end.

(** ** Gerador de comandos *)

Definition fresh_name (n : nat) : ident := "l" ++ show n.

Definition gen_target (G0 : list (ident * ty)) (u calls : bool) : G (expr * ty) :=
  oneOf_ (ret (EState "x", u8))
    (app [ ret (EState "x", u8) ; ret (EState "flag", TBool)
         ; ret (EState "y", i8) ; ret (EState "bb", b2)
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
             [ (3, t <- elems_ u8 [u8; TBool; i8; b2; b1] ;; i <- e t ;;
                   ret (SDecl t (fresh_name n) (Some i)))
             ; (4, tt <- gen_target G0 u calls ;; v <- e (snd tt) ;;
                   ret (SAssign (fst tt) v))
             ; (2, c <- e TBool ;; ret (SRequire c (Some (ELit TString (VStr "req")))))
             ; (1, c <- e TBool ;; ret (SRequire c None))
             ; (1, ret (SRevert (Some (ELit TString (VStr "rev")))))
             ; (1, ret (SDecl TString (fresh_name n) (Some (ELit TString (VStr "s")))))
             ; (1, c <- e TBool ;; ret (SAssert c))
             ; (2, a <- e u8 ;; b <- e TBool ;; ret (SEmit "E" [a; b]))
             ; (1, a <- e u8 ;; ret (SRevertErr "Er" [a]))
             ; (1, c <- e TBool ;; a <- e u8 ;; ret (SRequireErr c "Er" [a]))
             ; (1, v <- e u8 ;; ret (SReturn (Some v)))
             ; (if calls then 1 else 0, a <- e u8 ;; ret (SCall "g" [a] []))
               (** F13b: os retornos ligados a locais novas. *)
             ; (if calls then 1 else 0, a <- e u8 ;; ret (SCall "g" [a] [Some (fresh_name n)]))
             ; (if calls then 2 else 0, a <- e u8 ;;
                   xs <- elems_ [Some (fresh_name n); Some ("b" ++ fresh_name n)]
                           [ [Some (fresh_name n); Some ("b" ++ fresh_name n)]
                           ; [None; Some ("b" ++ fresh_name n)]
                           ; [Some (fresh_name n); None]
                           ; [] ] ;;
                   ret (SCall "g2" [a] xs))
             ; (if calls then 1 else 0, v <- e u8 ;;
                   ret (SLow (LtDecl (fresh_name n)) (EEnv EvThis) (EConv u8 u256 v)))
             ; (if calls then w else 0, a <- e u8 ;;
                   b <- nested (("t" ++ fresh_name n, u8) :: G0) u (n * 10 + 5) 2 ;;
                   c <- nested (("p" ++ fresh_name n, TUint 256) :: G0) u (n * 10 + 6) 1 ;;
                   d <- nested G0 u (n * 10 + 7) 1 ;;
                   ret (STry this_e "h" [u8] [u8] View None [a] [Some ("t" ++ fresh_name n)] b
                          (Some (Some ("m" ++ fresh_name n), d))
                          (Some (Some ("p" ++ fresh_name n), c)) (Some d)))
             ; (if calls then 1 else 0, a <- e u8 ;; m <- gen_mut ;;
                   match ext_h m a with
                   | EExt e0 f ps rs m' ev args =>
                       xs <- elems_ [] [[]; [Some (fresh_name n)]; [None]] ;;
                       ret (SExt e0 f ps rs m' ev args xs)
                   | _ => ret SBreak
                   end)
             ; (2 * w, c <- e TBool ;;
                       b1 <- nested G0 u (n * 10 + 1) 2 ;;
                       b2 <- nested G0 u (n * 10 + 2) 2 ;;
                       ret (SIf c (SBlock b1) (SBlock b2)))
             ; (w, c <- e TBool ;;
                   b <- nested G0 u (n * 10 + 3) 2 ;;
                   ret (SWhile c (SBlock b)))
             ; (if u then 0 else w, b <- nested G0 true (n * 10 + 4) 2 ;;
                                     ret (SUnchecked b)) ] ;;
      let G1 := match s with
                | SDecl TString _ _ => G0
                | SDecl t x _ => (x, t) :: G0
                | SLow (LtDecl x) _ _ => (x, TBool) :: G0
                | SCall "g" _ [Some x] | SExt _ _ _ _ _ _ _ [Some x] => (x, u8) :: G0
                | SCall "g2" _ [Some x; Some y] => (y, TBool) :: (x, u8) :: G0
                | SCall "g2" _ [None; Some y] => (y, TBool) :: G0
                | SCall "g2" _ [Some x; None] => (x, u8) :: G0
                | _ => G0
                end in
      ss <- go G1 u (S n) len' ;;
      ret (s :: ss)
    end.

(** No corpo de um modificador não há retornos: [return e] vira [return]. *)
Fixpoint mod_safe (s : stmt) : stmt :=
  match s with
  | SReturn (Some _) => SReturn None
  | SBlock ss => SBlock (map mod_safe ss)
  | SUnchecked ss => SUnchecked (map mod_safe ss)
  | SIf e s1 s2 => SIf e (mod_safe s1) (mod_safe s2)
  | SWhile e s1 => SWhile e (mod_safe s1)
  | STry e0 f ps rs m ev args rets b ce cp ca =>
      STry e0 f ps rs m ev args rets (map mod_safe b)
        (option_map (fun p => (fst p, map mod_safe (snd p))) ce)
        (option_map (fun p => (fst p, map mod_safe (snd p))) cp) (option_map (map mod_safe) ca)
  | _ => s
  end.

(** Metade dos corpos de [f] vem dentro de uma instância de modificador
    (ADR 0016), com comandos antes e depois do [_]. *)
Definition gen_modified (bf : list stmt) : G (list stmt) :=
  wrap <- arbitrary ;;
  if wrap : bool then
    pre <- gen_stmts 1 true [("mq", u8)] false 2000 2 ;;
    post <- gen_stmts 1 true [("mq", u8)] false 3000 2 ;;
    ret [SMod [("mq", u8)] [EVar "a"]
              (map mod_safe pre ++ SPlace bf :: map mod_safe post)]
  else ret bf.

(** Contrato com estado fixo, uma função interna [g] (que pode recursar) e
    a função pública [f], chamada pela transação. Nomes de locais distintos
    entre as funções, para não violar R-SHADOW por acaso. *)
Definition gen_contract : G contract :=
  bg <- gen_stmts 1 true [("p", u8); ("q", u8)] false 1000 3 ;;
  bh <- gen_stmts 1 true [("hp", u8); ("hq", u8)] false 4000 3 ;;
  bg2 <- gen_stmts 1 true [("p2", u8); ("q1", u8); ("q2", TBool)] false 7000 2 ;;
  br <- gen_stmts 1 true [] false 5000 2 ;;
  bfb <- gen_stmts 1 false [] false 6000 2 ;;
  hasr <- arbitrary ;; hasf <- arbitrary ;;
  bf0 <- gen_stmts 2 true [("a", u8); ("c", TBool); ("r", u8)] false 1 5 ;;
  bf <- gen_modified bf0 ;;
  ret (mkContract "QC"
    [ mkVar "x" u8 Public None false
    ; mkVar "y" i8 Public None false
    ; mkVar "bb" b2 Public None false
    ; mkVar "flag" TBool Internal None false
    ; mkVar "m" (TMapping u8 u8) Public None false
    ; mkVar "mm" (TMapping TAddress (TMapping u8 TBool)) Internal None false ]
    [ mkFun "g" [("p", u8)] [("q", u8)] Internal Nonpayable bg
    ; mkFun "g2" [("p2", u8)] [("q1", u8); ("q2", TBool)] Internal Nonpayable (map mod_safe bg2)
    ; mkFun "f" [("a", u8); ("c", TBool)] [("r", u8)] Public Payable bf
    ; mkFun "h" [("hp", u8)] [("hq", u8)] External Payable bh ]
    None
    [ mkEvent "E" [(u8, true); (TBool, false)] ]
    [ mkError "Er" [u8] ]
    (if hasr : bool then Some (mkFun "receive" [] [] External Payable (map mod_safe br)) else None)
    (if hasf : bool then Some (mkFun "fallback" [] [] External Payable (map mod_safe bfb)) else None)).

#[local] Instance show_contract : Show contract :=
  {| show := fun c => "<contrato " ++ c_name c ++ ">" |}.

(** O remetente começa com saldo; cada chamada a [f] ([payable]) envia 5 wei
    (ADR 0017). *)
Definition genesis : state := ZMap.set ZMap.empty 1 (mkAccount None SMap.empty 1000).

Definition deploy (P : program) (fuel : nat) : result (tx_result * state) :=
  interp_tx fuel P genesis (TxDeploy 1 100 "QC" [] 0 blk).

Definition call_f (P : program) (fuel : nat) (sg : state) (a : Z) (c : bool)
    : result (tx_result * state) :=
  interp_tx fuel P sg (TxCall 1 100 "f" [DVal (VInt a); DVal (VBool c)] 5 blk).

Definition not_stuck {A : Type} (r : result A) : bool :=
  match r with Stuck => false | _ => true end.

(** ** T3: programas bem tipados nunca ficam presos *)

Definition has_mod (C : contract) : string :=
  match find_fun (c_funs C) "f" with
  | Some fd => match fd_body fd with SMod _ _ _ :: _ => "modificador, " | _ => "" end
  | None => ""
  end.

Definition prop_safe (C : contract) (a : Z) (c : bool) : Checker :=
  let P := [C] in
  typecheck P ==>
    (match deploy P 50 with
    | Ok (TxSuccess _ _, sg) =>
        collect (has_mod C ++ match call_f P 300 sg (a mod 256) c with
                 | Ok (TxSuccess _ _, _) => "sucesso"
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

Fixpoint dval_eqb (d1 d2 : dval) : bool :=
  match d1, d2 with
  | DVal v1, DVal v2 => value_eqb v1 v2
  | DArr ds1, DArr ds2 | DTup ds1, DTup ds2 =>
      (fix go (l1 l2 : list dval) : bool :=
         match l1, l2 with
         | [], [] => true
         | x1 :: l1', x2 :: l2' => dval_eqb x1 x2 && go l1' l2'
         | _, _ => false
         end) ds1 ds2
  | _, _ => false
  end.

Definition dvals_eqb (ds1 ds2 : list dval) : bool :=
  (List.length ds1 =? List.length ds2)%nat
  && forallb (fun p => dval_eqb (fst p) (snd p)) (combine ds1 ds2).

Definition revdata_eqb (e1 e2 : revdata) : bool :=
  match e1, e2 with
  | RNone, RNone => true
  | RError s1, RError s2 => String.eqb s1 s2
  | RPanic c1, RPanic c2 => Z.eqb c1 c2
  | RCustom s1 ds1, RCustom s2 ds2 => String.eqb s1 s2 && dvals_eqb ds1 ds2
  | _, _ => false
  end.

Definition log_eqb (l1 l2 : list log_entry) : bool :=
  (List.length l1 =? List.length l2)%nat
  && forallb (fun p => Z.eqb (log_addr (fst p)) (log_addr (snd p))
                       && String.eqb (log_event (fst p)) (log_event (snd p))
                       && dvals_eqb (log_args (fst p)) (log_args (snd p)))
       (combine l1 l2).

Definition txres_eqb (r1 r2 : tx_result) : bool :=
  match r1, r2 with
  | TxSuccess vs1 l1, TxSuccess vs2 l2 => dvals_eqb vs1 vs2 && log_eqb l1 l2
  | TxReverted e1, TxReverted e2 => revdata_eqb e1 e2
  | TxInvalid, TxInvalid => true
  | _, _ => false
  end.

(** Estados comparados pelo que se observa do storage do contrato. *)
Definition observe (sg : state) : list (option sval) :=
  app [ read_storage sg 100 "x" []; read_storage sg 100 "flag" [];
        read_storage sg 100 "y" []; read_storage sg 100 "bb" [] ]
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
    | Ok (TxSuccess _ _, sg) =>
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

(** ** Aritmética checked nunca dá wrap

    Em [uint8] e [int8]: um resultado normal é o valor exato e cabe no tipo;
    senão é [Panic(0x11)] ou [Panic(0x12)]. *)

Definition range_of (t : ty) : Z * Z :=
  if is_signed t then ((-128)%Z, 127%Z) else (0%Z, 255%Z).

Definition prop_checked (t : ty) (op : binop) (z1 z2 : Z) : bool :=
  let '(lo, hi) := range_of t in
  let a := (lo + Z.modulo z1 256)%Z in
  let b := (match op with BExp => Z.modulo z2 20 | _ => lo + Z.modulo z2 256 end)%Z in
  match eval_binop op t Chk (VInt a) (VInt b) with
  | Some (XOk (VInt r)) =>
      Z.leb lo r && Z.leb r hi &&
      match op with
      | BAdd => Z.eqb r (a + b)
      | BSub => Z.eqb r (a - b)
      | BMul => Z.eqb r (a * b)
      | BDiv => Z.eqb r (Z.quot a b)
      | BMod => Z.eqb r (Z.rem a b)
      | BExp => Z.eqb r (a ^ b)
      | _ => true
      end
  | Some (XRev (RPanic code)) => Z.eqb code panic_overflow || Z.eqb code panic_div
  | _ => false
  end.

Definition gen_z : G Z := choose ((-1000)%Z, 100000%Z).

#[local] Instance show_binop : Show binop :=
  {| show := fun op => match op with
                       | BAdd => "+" | BSub => "-" | BMul => "*" | BDiv => "/" | BMod => "%"
                       | BExp => "**" | _ => "outro"
                       end |}.

#[local] Instance show_ty : Show ty :=
  {| show := fun t => match t with TInt _ => "int8" | _ => "uint8" end |}.

QuickChick (forAll (elems_ u8 [u8; i8]) (fun t =>
  forAll (elems_ BAdd [BAdd; BSub; BMul; BDiv; BMod; BExp]) (fun op =>
  forAll gen_z (fun z1 => forAll gen_z (fun z2 => prop_checked t op z1 z2))))).
