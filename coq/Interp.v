(** * Interp — semântica funcional: interpretador com fuel

    Implementa as mesmas regras de [Semantics.v] como funções. Cada chamada
    recursiva consome uma unidade de fuel; o esgotamento produz [OutOfFuel],
    distinto de um revert. [Stuck] é uma configuração presa, que a semântica
    relacional não deriva; o teorema de segurança de tipos ([TypeSafety.v])
    mostra que programas bem tipados nunca chegam a ela.

    Teoremas que ligam as duas semânticas: [Soundness.v] (T1) e
    [Completeness.v] (completude, de que sai o determinismo T2). *)

From Stdlib Require Import ZArith String List Bool.
From SolPbt Require Import Maps Syntax Values Keccak State.
Import ListNotations.
Local Open Scope Z_scope.

Inductive result (A : Type) : Type :=
| Ok (a : A)
| OutOfFuel
| Stuck.
Arguments Ok {A} a.
Arguments OutOfFuel {A}.
Arguments Stuck {A}.

(** Encadeamento: propaga [OutOfFuel] e [Stuck]. São notações, e não
    funções, para que as provas vejam diretamente os [match]. *)
Notation "'let!' x := e 'in' k" :=
  (match e with Ok x => k | OutOfFuel => OutOfFuel | Stuck => Stuck end)
  (at level 200, x name, e at level 100, k at level 200).

Notation "'opt!' x := e 'in' k" :=
  (match e with Some x => k | None => Stuck end)
  (at level 200, x name, e at level 100, k at level 200).

(** O fuel basta para uma alocação ou cópia de custo [c] (seção
    "Fidelidade", item "Alocação de memória"). *)
Definition afford (fuel : nat) (c : Z) : bool := c <=? Z.of_nat fuel.

Section Interp.
(** O programa: as chamadas externas buscam nele o código do destino. *)
Variable P : program.

Fixpoint eval_e (fuel : nat) (F : frame) (rho : locals) (sg : mstate) (e : expr)
    {struct fuel} : result (xres value * mstate) :=
  match fuel with
  | O => OutOfFuel
  | S n =>
    match e with
    | ELit _ v => Ok (XOk v, sg)
    | EEnv a => Ok (XOk (env_value F a), sg)
    | EVar _ | EState _ | EIndex _ _ | EArrIdx _ _ | EField _ _ =>
        let! r := eval_p n F rho sg e in
        match r with
        | (XOk l, sg') => opt! v := load F rho sg' l in Ok (XOk v, sg')
        | (XRev err, sg') => Ok (XRev err, sg')
        end
    | EUn op t m e1 =>
        let! r := eval_e n F rho sg e1 in
        match r with
        | (XOk v, sg') => opt! r' := eval_unop op t m v in Ok (r', sg')
        | (XRev err, sg') => Ok (XRev err, sg')
        end
    | EConv t1 t2 e1 =>
        let! r := eval_e n F rho sg e1 in
        match r with
        | (XOk v, sg') => opt! r' := eval_conv t1 t2 v in Ok (r', sg')
        | (XRev err, sg') => Ok (XRev err, sg')
        end
    | EByteAt m e1 e2 =>
        let! r1 := eval_e n F rho sg e1 in
        match r1 with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk (VInt z), sg1) =>
            let! r2 := eval_e n F rho sg1 e2 in
            match r2 with
            | (XRev err, sg2) => Ok (XRev err, sg2)
            | (XOk (VInt i), sg2) => Ok (byte_at m z i, sg2)
            | (XOk _, _) => Stuck
            end
        | (XOk _, _) => Stuck
        end
    | ECond e0 e1 e2 =>
        let! r0 := eval_e n F rho sg e0 in
        match r0 with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk (VBool true), sg1) => eval_e n F rho sg1 e1
        | (XOk (VBool false), sg1) => eval_e n F rho sg1 e2
        | (XOk _, _) => Stuck
        end
    | EBin op t m e1 e2 =>
        let! r1 := eval_e n F rho sg e1 in
        match r1 with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk v1, sg1) =>
            let! r2 := eval_e n F rho sg1 e2 in
            match r2 with
            | (XRev err, sg2) => Ok (XRev err, sg2)
            | (XOk v2, sg2) => opt! r := eval_binop op t m v1 v2 in Ok (r, sg2)
            end
        end
    | EAnd e1 e2 =>
        let! r1 := eval_e n F rho sg e1 in
        match r1 with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk (VBool false), sg1) => Ok (XOk (VBool false), sg1)
        | (XOk (VBool true), sg1) =>
            let! r2 := eval_e n F rho sg1 e2 in
            match r2 with
            | (XRev err, sg2) => Ok (XRev err, sg2)
            | (XOk (VBool b), sg2) => Ok (XOk (VBool b), sg2)
            | (XOk _, _) => Stuck
            end
        | (XOk _, _) => Stuck
        end
    | EOr e1 e2 =>
        let! r1 := eval_e n F rho sg e1 in
        match r1 with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk (VBool true), sg1) => Ok (XOk (VBool true), sg1)
        | (XOk (VBool false), sg1) =>
            let! r2 := eval_e n F rho sg1 e2 in
            match r2 with
            | (XRev err, sg2) => Ok (XRev err, sg2)
            | (XOk (VBool b), sg2) => Ok (XOk (VBool b), sg2)
            | (XOk _, _) => Stuck
            end
        | (XOk _, _) => Stuck
        end
    | ELength e1 =>
        let! r := eval_e n F rho sg e1 in
        match r with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk (VPtr s ks), sg1) =>
            opt! sv := read_storage (ms_st sg1) (fr_this F) s ks in
            opt! len := sv_length sv in
            Ok (XOk (VInt len), sg1)
        | (XOk (VRef r0), sg1) =>
            opt! len := h_length (ms_heap sg1) r0 in
            Ok (XOk (VInt len), sg1)
        | (XOk _, _) => Stuck
        end
    | ECall f args =>
        let! r := eval_l n F rho sg args in
        match r with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk vs, sg1) =>
            let! c := call n F sg1 f vs in
            match c with
            | (XRev err, sg2) => Ok (XRev err, sg2)
            | (XOk [v], sg2) => Ok (XOk v, sg2)
            | (XOk _, _) => Stuck
            end
        end
    | EToMem t e1 =>
        let! r := eval_e n F rho sg e1 in
        match r with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk (VPtr s ks), sg1) =>
            opt! sv := read_storage (ms_st sg1) (fr_this F) s ks in
            if afford n (sv_cost t sv) then
              match alloc_sv t sv (ms_heap sg1) with
              | Some (v, h') => Ok (XOk v, mkMS h' (ms_st sg1) (ms_log sg1))
              | None => Stuck
              end
            else OutOfFuel
        | (XOk _, _) => Stuck
        end
    | EStruct t args =>
        let! r := eval_l n F rho sg args in
        match r with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk vs, sg1) =>
            match h_alloc (HObj t vs) (ms_heap sg1) with
            | (r0, h') => Ok (XOk (VRef r0), mkMS h' (ms_st sg1) (ms_log sg1))
            end
        end
    | ENew t e1 =>
        let! r := eval_e n F rho sg e1 in
        match r with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk (VInt k), sg1) =>
            if alloc_ok k then
              if afford n (new_cost t k) then
                match alloc_new t k (ms_heap sg1) with
                | (v, h') => Ok (XOk v, mkMS h' (ms_st sg1) (ms_log sg1))
                end
              else OutOfFuel
            else Ok (XRev (RPanic panic_alloc), sg1)
        | (XOk _, _) => Stuck
        end
    | EBalance e1 =>
        let! r := eval_e n F rho sg e1 in
        match r with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk (VInt a), sg1) => Ok (XOk (VInt (balance_of (ms_st sg1) a)), sg1)
        | (XOk _, _) => Stuck
        end
    | EExt e0 f ps rs m ev args =>
        let! r := ext_c n F rho sg e0 f ps rs m ev args in
        match r with
        | (COk [v], sg1) => Ok (XOk v, sg1)
        | (CRev err, sg1) | (CFail err, sg1) => Ok (XRev err, sg1)
        | (COk _, _) => Stuck
        end
    | EKeccak p ts args =>
        let! r := eval_l n F rho sg args in
        match r with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk vs, sg1) => Ok (XOk (VInt (keccak_abi p ts vs)), sg1)
        end
    end
  end

with eval_p (fuel : nat) (F : frame) (rho : locals) (sg : mstate) (e : expr)
    {struct fuel} : result (xres place * mstate) :=
  match fuel with
  | O => OutOfFuel
  | S n =>
    match e with
    | EVar x => Ok (XOk (PVar x), sg)
    | EState s => Ok (XOk (PSt s []), sg)
    | EIndex e1 e2 =>
        let! r1 := eval_e n F rho sg e1 in
        match r1 with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk (VPtr s ks), sg1) =>
            let! r2 := eval_e n F rho sg1 e2 in
            match r2 with
            | (XRev err, sg2) => Ok (XRev err, sg2)
            | (XOk v, sg2) =>
                opt! k := key_of v in Ok (XOk (PSt s (ks ++ [SelKey k])), sg2)
            end
        | (XOk _, _) => Stuck
        end
    | EField e1 i =>
        let! r1 := eval_e n F rho sg e1 in
        match r1 with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk (VPtr s ks), sg1) => Ok (XOk (PSt s (ks ++ [SelField i])), sg1)
        | (XOk (VRef r0), sg1) => Ok (XOk (PMem r0 (Z.of_nat i)), sg1)
        | (XOk _, _) => Stuck
        end
    | EArrIdx e1 e2 =>
        let! r1 := eval_e n F rho sg e1 in
        match r1 with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk (VPtr s ks), sg1) =>
            let! r2 := eval_e n F rho sg1 e2 in
            match r2 with
            | (XRev err, sg2) => Ok (XRev err, sg2)
            | (XOk (VInt i), sg2) =>
                opt! sv := read_storage (ms_st sg2) (fr_this F) s ks in
                opt! len := sv_length sv in
                if (0 <=? i) && (i <? len) then Ok (XOk (PSt s (ks ++ [SelIdx i])), sg2)
                else Ok (XRev (RPanic panic_index), sg2)
            | (XOk _, _) => Stuck
            end
        | (XOk (VRef r0), sg1) =>
            let! r2 := eval_e n F rho sg1 e2 in
            match r2 with
            | (XRev err, sg2) => Ok (XRev err, sg2)
            | (XOk (VInt i), sg2) =>
                opt! len := h_length (ms_heap sg2) r0 in
                if (0 <=? i) && (i <? len) then Ok (XOk (PMem r0 i), sg2)
                else Ok (XRev (RPanic panic_index), sg2)
            | (XOk _, _) => Stuck
            end
        | (XOk _, _) => Stuck
        end
    | _ => Stuck
    end
  end

with eval_l (fuel : nat) (F : frame) (rho : locals) (sg : mstate) (es : list expr)
    {struct fuel} : result (xres (list value) * mstate) :=
  match fuel with
  | O => OutOfFuel
  | S n =>
    match es with
    | [] => Ok (XOk [], sg)
    | e :: es' =>
        let! r := eval_e n F rho sg e in
        match r with
        | (XRev err, sg1) => Ok (XRev err, sg1)
        | (XOk v, sg1) =>
            let! r' := eval_l n F rho sg1 es' in
            match r' with
            | (XRev err, sg2) => Ok (XRev err, sg2)
            | (XOk vs, sg2) => Ok (XOk (v :: vs), sg2)
            end
        end
    end
  end

with call (fuel : nat) (F : frame) (sg : mstate) (f : ident) (vs : list value)
    {struct fuel} : result (xres (list value) * mstate) :=
  match fuel with
  | O => OutOfFuel
  | S n =>
    opt! fd := find_fun (c_funs (fr_contract F)) f in
    if afford n (rets_cost (fd_rets fd)) then
    opt! p := init_locals (fd_params fd) (fd_rets fd) vs (ms_heap sg) in
    let (rho0, h0) := p in
    let! r := exec_s n F (map fst (fd_rets fd)) rho0 (mkMS h0 (ms_st sg) (ms_log sg)) (SBlock (fd_body fd)) in
    match r with
    | (ONorm, rhof, sg') | (ORet, rhof, sg') =>
        opt! rets := get_rets rhof (fd_rets fd) in Ok (XOk rets, sg')
    | (ORev err, _, sg') => Ok (XRev err, sg')
    | (OBrk, _, _) | (OCont, _, _) => Stuck
    end
    else OutOfFuel
  end

with exec_s (fuel : nat) (F : frame) (ys : list ident) (rho : locals) (sg : mstate)
    (s : stmt) {struct fuel} : result (outcome * locals * mstate) :=
  match fuel with
  | O => OutOfFuel
  | S n =>
    match s with
    | SDecl t x None =>
        if afford n (local_cost t) then
          match local_zero t (ms_heap sg) with
          | (v, h') => Ok (ONorm, SMap.set rho x v, mkMS h' (ms_st sg) (ms_log sg))
          end
        else OutOfFuel
    | SDecl _ x (Some e) =>
        let! r := eval_e n F rho sg e in
        match r with
        | (XOk v, sg1) => Ok (ONorm, SMap.set rho x v, sg1)
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        end
    | SAssign lv e =>
        let! r := eval_e n F rho sg e in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk v, sg1) =>
            let! r' := eval_p n F rho sg1 lv in
            match r' with
            | (XRev err, sg2) => Ok (ORev err, rho, sg2)
            | (XOk l, sg2) =>
                if static_block F l then Ok (ORev RNone, rho, sg2) else
                match store F rho sg2 l v with
                | Some (rho', sg3) => Ok (ONorm, rho', sg3)
                | None => Stuck
                end
            end
        end
    | SOpAssign op t m lv e =>
        let! r := eval_e n F rho sg e in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk v2, sg1) =>
            let! r' := eval_p n F rho sg1 lv in
            match r' with
            | (XRev err, sg2) => Ok (ORev err, rho, sg2)
            | (XOk l, sg2) =>
                opt! v1 := load F rho sg2 l in
                opt! b := eval_binop op t m v1 v2 in
                match b with
                | XRev err => Ok (ORev err, rho, sg2)
                | XOk v =>
                    if static_block F l then Ok (ORev RNone, rho, sg2) else
                    match store F rho sg2 l v with
                    | Some (rho', sg3) => Ok (ONorm, rho', sg3)
                    | None => Stuck
                    end
                end
            end
        end
    | SCall f args xs =>
        let! r := eval_l n F rho sg args in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk vs, sg1) =>
            let! c := call n F sg1 f vs in
            match c with
            | (XRev err, sg2) => Ok (ORev err, rho, sg2)
            | (XOk rets, sg2) => Ok (ONorm, bind_opt rho xs rets, sg2)
            end
        end
    | SBlock ss | SUnchecked ss =>
        let! r := exec_ss n F ys rho sg ss in
        match r with
        | (o, rho', sg') => Ok (o, SMap.restrict rho' rho, sg')
        end
    | SIf e s1 s2 =>
        let! r := eval_e n F rho sg e in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk (VBool b), sg1) => exec_s n F ys rho sg1 (if b then s1 else s2)
        | (XOk _, _) => Stuck
        end
    | SWhile e body =>
        let! r := eval_e n F rho sg e in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk (VBool false), sg1) => Ok (ONorm, rho, sg1)
        | (XOk (VBool true), sg1) =>
            let! r' := exec_s n F ys rho sg1 body in
            match r' with
            | (o, rho1, sg2) =>
                match loop_exit o with
                | Some o' => Ok (o', rho1, sg2)
                | None => exec_s n F ys rho1 sg2 (SWhile e body)
                end
            end
        | (XOk _, _) => Stuck
        end
    | SBreak => Ok (OBrk, rho, sg)
    | SContinue => Ok (OCont, rho, sg)
    | SReturn None => Ok (ORet, rho, sg)
    | SReturn (Some e) =>
        let! r := eval_e n F rho sg e in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk v, sg1) =>
            match ys with
            | [y] => Ok (ORet, SMap.set rho y v, sg1)
            | _ => Stuck
            end
        end
    | SRequire e m =>
        let! r := eval_e n F rho sg e in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk (VBool b), sg1) =>
            let! r2 := eval_l n F rho sg1 (msg_args m) in
            match r2 with
            | (XRev err, sg2) => Ok (ORev err, rho, sg2)
            | (XOk vs, sg2) =>
                opt! err := msg_data vs in
                Ok (if b then ONorm else ORev err, rho, sg2)
            end
        | (XOk _, _) => Stuck
        end
    | SRevert m =>
        let! r := eval_l n F rho sg (msg_args m) in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk vs, sg1) =>
            opt! err := msg_data vs in
            Ok (ORev err, rho, sg1)
        end
    | SEmit ev args =>
        let! r := eval_l n F rho sg args in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk vs, sg1) =>
            opt! ed := find_event (c_events (fr_contract F)) ev in
            if fr_static F then Ok (ORev RNone, rho, sg1) else
            let ds := prof_args (ms_heap sg1) (map fst (ev_params ed)) vs in
            if dfits ds (Z.of_nat n) then Ok (ONorm, rho, emit_log sg1 (fr_this F) ev ds)
            else OutOfFuel
        end
    | SRevertErr er args =>
        let! r := eval_l n F rho sg args in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk vs, sg1) =>
            opt! ed := find_error (c_errors (fr_contract F)) er in
            let ds := prof_args (ms_heap sg1) (er_params ed) vs in
            if dfits ds (Z.of_nat n) then Ok (ORev (RCustom (err_sig ed) ds), rho, sg1)
            else OutOfFuel
        end
    | SRequireErr e er args =>
        let! r := eval_e n F rho sg e in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk (VBool b), sg1) =>
            let! r2 := eval_l n F rho sg1 args in
            match r2 with
            | (XRev err, sg2) => Ok (ORev err, rho, sg2)
            | (XOk vs, sg2) =>
                if b then Ok (ONorm, rho, sg2) else
                opt! ed := find_error (c_errors (fr_contract F)) er in
                let ds := prof_args (ms_heap sg2) (er_params ed) vs in
                if dfits ds (Z.of_nat n) then Ok (ORev (RCustom (err_sig ed) ds), rho, sg2)
                else OutOfFuel
            end
        | (XOk _, _) => Stuck
        end
    | SMod ps args body =>
        let! r := eval_l n F rho sg args in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk vs, sg1) =>
            opt! rho1 := bind_params rho ps vs in
            let! r' := exec_ss n F ys rho1 sg1 body in
            match r' with
            | (o, rho', sg') => Ok (catch_ret o, SMap.restrict rho' rho, sg')
            end
        end
    | SPlace ss =>
        let! r := exec_ss n F ys rho sg ss in
        match r with
        | (o, rho', sg') => Ok (catch_ret o, SMap.restrict rho' rho, sg')
        end
    | SExt e0 f ps rs m ev args xs =>
        let! r := ext_c n F rho sg e0 f ps rs m ev args in
        match r with
        | (COk us, sg1) => Ok (ONorm, bind_opt rho xs us, sg1)
        | (CRev err, sg1) | (CFail err, sg1) => Ok (ORev err, rho, sg1)
        end
    | SLow k ea ev =>
        let! r := eval_l n F rho sg [ea; ev] in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk [VInt a; VInt v], sg1) =>
            if fr_static F && negb (v =? 0) then Ok (ORev RNone, rho, sg1) else
            let! r' := msg_c n (mkMsg (fr_this F) a v EmptyString [] [] (fr_static F)
                                  (fr_block F) true) (ms_st sg1) (ms_log sg1) in
            match r' with
            | (XOk _, st', lg') => Ok (ONorm, low_bind rho k true, mkMS (ms_heap sg1) st' lg')
            | (XRev _, st', lg') => Ok (ONorm, low_bind rho k false, mkMS (ms_heap sg1) st' lg')
            end
        | (XOk _, _) => Stuck
        end
    | STry e0 f ps rs m ev args rets body cerr cpanic call =>
        let! r := ext_c n F rho sg e0 f ps rs m ev args in
        match r with
        | (CRev err, sg1) => Ok (ORev err, rho, sg1)
        | (COk us, sg1) =>
            let! r' := exec_ss n F ys (bind_opt rho rets us) sg1 body in
            match r' with (o, rho', sg') => Ok (o, SMap.restrict rho' rho, sg') end
        | (CFail err, sg1) =>
            match catch_sel cerr cpanic call rho err with
            | None => Ok (ORev err, rho, sg1)
            | Some (rho1, b) =>
                let! r' := exec_ss n F ys rho1 sg1 b in
                match r' with (o, rho', sg') => Ok (o, SMap.restrict rho' rho, sg') end
            end
        end
    | SAssert e =>
        let! r := eval_e n F rho sg e in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk (VBool b), sg1) =>
            Ok (if b then ONorm else ORev (RPanic panic_assert), rho, sg1)
        | (XOk _, _) => Stuck
        end
    | SDelete lv =>
        let! r := eval_p n F rho sg lv in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk l, sg1) =>
            if static_block F l then Ok (ORev RNone, rho, sg1) else
            if afford n (delete_cost rho sg1 l) then
              match delete F rho sg1 l with
              | Some (rho', sg2) => Ok (ONorm, rho', sg2)
              | None => Stuck
              end
            else OutOfFuel
        end
    | SPush lv oe =>
        let! r := eval_e n F rho sg lv in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk (VPtr s ks), sg1) =>
            match oe with
            | None =>
                opt! sv := read_storage (ms_st sg1) (fr_this F) s ks in
                match push_sv None sv with
                | Some None => Ok (ORev (RPanic panic_alloc), rho, sg1)
                | Some (Some sv') =>
                    if fr_static F then Ok (ORev RNone, rho, sg1) else
                    opt! st2 := update_storage (ms_st sg1) (fr_this F) s ks (fun _ => Some sv') in
                    Ok (ONorm, rho, mkMS (ms_heap sg1) st2 (ms_log sg1))
                | None => Stuck
                end
            | Some e =>
                let! r2 := eval_e n F rho sg1 e in
                match r2 with
                | (XRev err, sg2) => Ok (ORev err, rho, sg2)
                | (XOk v, sg2) =>
                    opt! y := src_sval F sg2 v in
                    opt! sv := read_storage (ms_st sg2) (fr_this F) s ks in
                    match push_sv (Some y) sv with
                    | Some None => Ok (ORev (RPanic panic_alloc), rho, sg2)
                    | Some (Some sv') =>
                        if fr_static F then Ok (ORev RNone, rho, sg2) else
                        opt! st3 := update_storage (ms_st sg2) (fr_this F) s ks (fun _ => Some sv') in
                        Ok (ONorm, rho, mkMS (ms_heap sg2) st3 (ms_log sg2))
                    | None => Stuck
                    end
                end
            end
        | (XOk _, _) => Stuck
        end
    | SPop lv =>
        let! r := eval_e n F rho sg lv in
        match r with
        | (XRev err, sg1) => Ok (ORev err, rho, sg1)
        | (XOk (VPtr s ks), sg1) =>
            opt! sv := read_storage (ms_st sg1) (fr_this F) s ks in
            match pop_sv sv with
            | Some None => Ok (ORev (RPanic panic_pop), rho, sg1)
            | Some (Some sv') =>
                if fr_static F then Ok (ORev RNone, rho, sg1) else
                opt! st2 := update_storage (ms_st sg1) (fr_this F) s ks (fun _ => Some sv') in
                Ok (ONorm, rho, mkMS (ms_heap sg1) st2 (ms_log sg1))
            | None => Stuck
            end
        | (XOk _, _) => Stuck
        end
    end
  end

with exec_ss (fuel : nat) (F : frame) (ys : list ident) (rho : locals) (sg : mstate)
    (ss : list stmt) {struct fuel} : result (outcome * locals * mstate) :=
  match fuel with
  | O => OutOfFuel
  | S n =>
    match ss with
    | [] => Ok (ONorm, rho, sg)
    | s :: ss' =>
        let! r := exec_s n F ys rho sg s in
        match r with
        | (ONorm, rho1, sg1) => exec_ss n F ys rho1 sg1 ss'
        | (o, rho1, sg1) => Ok (o, rho1, sg1)
        end
    end
  end

(** E-Ext. Tomar os argumentos como valores profundos e alocar os retornos
    custa o tamanho deles em fuel ([dfits], [afford]). *)
with ext_c (fuel : nat) (F : frame) (rho : locals) (sg : mstate) (e0 : expr) (f : ident)
    (ps rs : list ty) (m : mutability) (ev : option expr) (args : list expr)
    {struct fuel} : result (cres * mstate) :=
  match fuel with
  | O => OutOfFuel
  | S n =>
    let! r := eval_l n F rho sg (e0 :: value_expr ev :: args) in
    match r with
    | (XRev err, sg1) => Ok (CRev err, sg1)
    | (XOk (VInt a :: VInt v :: vs), sg1) =>
        if fr_static F && negb (v =? 0) then Ok (CRev RNone, sg1)
        else if negb (has_code (ms_st sg1) a) then Ok (CRev RNone, sg1)
        else
          let ds := prof_args (ms_heap sg1) ps vs in
          if dfits ds (Z.of_nat n) then
            let! r' := msg_c n (mkMsg (fr_this F) a v f ps ds (fr_static F || is_static m)
                                  (fr_block F) false) (ms_st sg1) (ms_log sg1) in
            match r' with
            | (XRev err, st', lg') => Ok (CFail err, mkMS (ms_heap sg1) st' lg')
            | (XOk (ts, ds2), st', lg') =>
                match trad_l rs ts ds2 with
                | None => Ok (CRev RNone, mkMS (ms_heap sg1) st' lg')
                | Some ds' =>
                    if afford n (dsizes ds') then
                      let '(us, h2) := alloc_rets rs ds' (ms_heap sg1) in
                      Ok (COk us, mkMS h2 st' lg')
                    else OutOfFuel
                end
            end
          else OutOfFuel
    | (XOk _, _) => Stuck
    end
  end

(** Chamada de mensagem (M1–M5). *)
with msg_c (fuel : nat) (m : msg) (st : state) (lg : list log_entry) {struct fuel}
    : result (xres (list ty * list dval) * state * list log_entry) :=
  match fuel with
  | O => OutOfFuel
  | S n =>
    if negb (value_ok st (m_from m) (m_to m) (m_value m)) then Ok (XRev RNone, st, lg)
    else if negb (has_code st (m_to m)) then
      Ok (XOk ([], []), transfer st (m_from m) (m_to m) (m_value m), lg)
    else
      opt! acc := ZMap.get st (m_to m) in
      opt! cn := acc_code acc in
      opt! C := find_contract P cn in
      match entry_of C m with
      | None =>
          match alt_entry C (m_empty m) with
          | None => Ok (XRev RNone, st, lg)
          | Some fd =>
              if negb (payable_ok (m_value m) (is_payable (fd_mut fd))) then Ok (XRev RNone, st, lg)
              else
                let! r := exec_s n (mkFrame (m_to m) C (m_from m) (m_value m) (m_static m) (m_block m))
                            [] SMap.empty
                            (mkMS empty_heap (transfer st (m_from m) (m_to m) (m_value m)) lg)
                            (SBlock (fd_body fd)) in
                match r with
                | (ONorm, _, sg') | (ORet, _, sg') => Ok (XOk ([], []), ms_st sg', ms_log sg')
                | (ORev err, _, _) => Ok (XRev err, st, lg)
                | (OBrk, _, _) | (OCont, _, _) => Stuck
                end
          end
      | Some (EntFun fd) =>
          if negb (payable_ok (m_value m) (is_payable (fd_mut fd))) then Ok (XRev RNone, st, lg)
          else
            match trad_l (map snd (fd_params fd)) (m_tys m) (m_args m) with
            | None => Ok (XRev RNone, st, lg)
            | Some ds =>
                if afford n (dsizes ds) then
                  let '(vs, h0) := alloc_args (fd_params fd) ds empty_heap in
                  let! r := call n (mkFrame (m_to m) C (m_from m) (m_value m) (m_static m) (m_block m))
                              (mkMS h0 (transfer st (m_from m) (m_to m) (m_value m)) lg)
                              (m_fun m) vs in
                  match r with
                  | (XOk rets, sg') =>
                      let ds' := prof_rets (ms_heap sg') (fd_rets fd) rets in
                      if dfits ds' (Z.of_nat n) then
                        Ok (XOk (map snd (fd_rets fd), ds'), ms_st sg', ms_log sg')
                      else OutOfFuel
                  | (XRev err, _) => Ok (XRev err, st, lg)
                  end
                else OutOfFuel
            end
      | Some (EntGetter vd) =>
          if negb (m_value m =? 0) then Ok (XRev RNone, st, lg)
          else
            match trad_l (fst (getter_sig (vd_type vd))) (m_tys m) (m_args m) with
            | None => Ok (XRev RNone, st, lg)
            | Some ds =>
                opt! sv := read_storage st (m_to m) (vd_name vd) [] in
                opt! r := getter_read (vd_type vd) sv ds in
                match r with
                | XOk ds' =>
                    if dfits ds' (Z.of_nat n) then
                      Ok (XOk (snd (getter_sig (vd_type vd)), ds'), st, lg)
                    else OutOfFuel
                | XRev err => Ok (XRev err, st, lg)
                end
            end
      end
  end.

(** ** Implantação e transações *)

Fixpoint exec_inits_i (fuel : nat) (F : frame) (sg : mstate) (vds : list var_decl)
    : result (xres unit * mstate) :=
  match vds with
  | [] => Ok (XOk tt, sg)
  | vd :: vds' =>
      match vd_init vd with
      | None => exec_inits_i fuel F sg vds'
      | Some e =>
          let! r := eval_e fuel F SMap.empty sg e in
          match r with
          | (XRev err, sg1) => Ok (XRev err, sg1)
          | (XOk v, sg1) =>
              opt! st2 := write_storage (ms_st sg1) (fr_this F) (vd_name vd) [] v in
              exec_inits_i fuel F (mkMS (ms_heap sg1) st2 (ms_log sg1)) vds'
          end
      end
  end.

Definition exec_ctor_i (fuel : nat) (F : frame) (sg : mstate) (oc : option ctor_decl)
    (vs : list value) : result (xres unit * mstate) :=
  match oc with
  | None => match vs with [] => Ok (XOk tt, sg) | _ :: _ => Stuck end
  | Some cd =>
      opt! rho0 := bind_params SMap.empty (cd_params cd) vs in
      let! r := exec_s fuel F [] rho0 sg (SBlock (cd_body cd)) in
      match r with
      | (ONorm, _, sg') | (ORet, _, sg') => Ok (XOk tt, sg')
      | (ORev err, _, sg') => Ok (XRev err, sg')
      | (OBrk, _, _) | (OCont, _, _) => Stuck
      end
  end.

End Interp.

(** Em todo revert, a transação devolve o estado [sg] anterior a ela. Alocar
    os argumentos e devolver os retornos custa o tamanho dos valores
    profundos; [dfits] para assim que o fuel acaba (ADR 0013). *)
Definition interp_tx (fuel : nat) (P : program) (sg : state) (t : tx)
    : result (tx_result * state) :=
  match t with
  | TxCall from to f args v b =>
      if negb (call_valid sg from to v b) then Ok (TxInvalid, sg)
      else if negb (has_code sg to) then Ok (TxSuccess [] [], transfer sg from to v)
      else
        opt! acc := ZMap.get sg to in
        opt! cn := acc_code acc in
        opt! C := find_contract P cn in
        match dispatch C f with
        | None =>
            let! r := msg_c P fuel (mkMsg from to v f [] args false b false) sg [] in
            match r with
            | (XOk (_, ds), st', lg') => Ok (TxSuccess ds lg', st')
            | (XRev err, _, _) => Ok (TxReverted err, sg)
            end
        | Some (EntFun fd) =>
            if negb (payable_ok v (is_payable (fd_mut fd))) then Ok (TxReverted RNone, sg) else
            if dvals_ok (fd_params fd) args then
              if negb (afford fuel (dsizes args)) then OutOfFuel else
              let '(vs, h0) := alloc_args (fd_params fd) args empty_heap in
              let! r := call P fuel (mkFrame to C from v false b) (mkMS h0 (transfer sg from to v) []) f vs in
              match r with
              | (XOk rets, sg') =>
                  let ds := prof_rets (ms_heap sg') (fd_rets fd) rets in
                  if dfits ds (Z.of_nat fuel) then Ok (TxSuccess ds (ms_log sg'), ms_st sg')
                  else OutOfFuel
              | (XRev err, _) => Ok (TxReverted err, sg)
              end
            else Ok (TxReverted RNone, sg)
        | Some (EntGetter vd) =>
            if negb (v =? 0) then Ok (TxReverted RNone, sg) else
            opt! sv := read_storage sg to (vd_name vd) [] in
            opt! r := getter_read (vd_type vd) sv args in
            match r with
            | XOk ds => if dfits ds (Z.of_nat fuel) then Ok (TxSuccess ds [], sg) else OutOfFuel
            | XRev err => Ok (TxReverted err, sg)
            end
        end
  | TxSend from to v b =>
      if negb (call_valid sg from to v b) then Ok (TxInvalid, sg)
      else
        let! r := msg_c P fuel (mkMsg from to v EmptyString [] [] false b true) sg [] in
        match r with
        | (XOk (_, ds), st', lg') => Ok (TxSuccess ds lg', st')
        | (XRev err, _, _) => Ok (TxReverted err, sg)
        end
  | TxDeploy from a c args v b =>
      if negb (deploy_valid sg from a v b) then Ok (TxInvalid, sg)
      else
        match find_contract P c with
        | None => Ok (TxInvalid, sg)
        | Some C =>
            if negb (payable_ok v (ctor_payable C)) then Ok (TxReverted RNone, sg)
            else if negb (dvals_ok (ctor_params C) args) then Ok (TxReverted RNone, sg)
            else if negb (afford fuel (dsizes args)) then OutOfFuel
            else
              let F := mkFrame a C from v false b in
              let! r := exec_inits_i P fuel F
                          (mkMS empty_heap (new_account (transfer sg from a v) a C) [])
                          (c_vars C) in
              match r with
              | (XRev err, _) => Ok (TxReverted err, sg)
              | (XOk _, sg1) =>
                  let '(vs, h1) := alloc_args (ctor_params C) args (ms_heap sg1) in
                  let! r' := exec_ctor_i P fuel F (mkMS h1 (ms_st sg1) (ms_log sg1)) (c_ctor C) vs in
                  match r' with
                  | (XRev err, _) => Ok (TxReverted err, sg)
                  | (XOk _, sg2) => Ok (TxSuccess [] (ms_log sg2), set_code (ms_st sg2) a c)
                  end
              end
        end
  end.
