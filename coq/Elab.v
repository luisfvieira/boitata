(** * Elab — elaboração da forma concreta para a anotada (ADR 0010)

    Transcrição da seção "Elaboração" da especificação e das regras de
    tipagem da forma concreta (seções "Tipos de expressão e literais",
    "Conversões implícitas", "Tipo comum", "Conversões explícitas" e
    "Operadores"): tipos literais, tipo móvel, [⇝], tipo comum, cálculo das
    expressões literais com precisão arbitrária e inserção das conversões
    implícitas.

    - [elab_e] é a relação de elaboração de expressões. Ela tipa a
      expressão concreta com um tipo [θ] (literal ou não) e, ao mesmo tempo,
      produz a expressão anotada; as funções auxiliares ([mob], [ct],
      [coerce], [elab_bin], ...) são as funções parciais da especificação.
    - [elab_s] elabora comandos: as regras S-* da forma concreta diferem das
      anotadas só por [θ ⊳ π] no lugar de tipos idênticos, e a elaboração
      realiza [⊳] com [coerce].
    - Um programa concreto é bem tipado ([concrete_wt]) quando se elabora e o
      resultado é bem tipado pelas regras de [Typing.v].
    - [elaborate] é a função extraída.

    Teoremas (seção 3 do PLANO, item 6):
    - [elab_sound]: o que [elaborate] devolve é a elaboração do programa e
      passa no type checker;
    - [elab_complete]: todo programa concreto bem tipado é aceito, e a
      elaboração devolvida é a da relação;
    - [elab_exp_typed]: cada expressão elaborada tem, na forma anotada,
      exatamente o tipo que a relação dá a ela;
    - [lit_fold_spec]: o cálculo eficiente das expressões literais coincide
      com as fórmulas da especificação. *)

From Stdlib Require Import ZArith String List Bool Lia.
From SolPbt Require Import Maps Syntax Values State Typing Typecheck Surface.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation "'let*' x := a 'in' b" :=
  (match a with Some x => b | None => None end)
  (at level 200, x name, a at level 100, b at level 200).

Fixpoint map_opt {A B : Type} (f : A -> option B) (l : list A) : option (list B) :=
  match l with
  | [] => Some []
  | x :: l' =>
      match f x, map_opt f l' with
      | Some y, Some l'' => Some (y :: l'')
      | _, _ => None
      end
  end.

(** ** Interfaces externas (ADR 0018)

    A elaboração de um contrato consulta a interface externa de cada contrato
    e interface do programa ([X_D] da seção "Chamadas"): para cada nome de
    função, os tipos dos parâmetros e dos retornos e a mutabilidade. Os
    getters das variáveis [public] são funções [view]. A tabela é calculada
    uma vez para o programa ([xtable]) e é um parâmetro de toda a
    elaboração. *)

Definition xsig : Type := (ident * (list ty * list ty * mutability))%type.
Definition xtable : Type := list (ident * list xsig).

Definition find_x (X : xtable) (d f : ident) : option (list ty * list ty * mutability) :=
  match find (fun p => String.eqb (fst p) d) X with
  | Some (_, sigs) =>
      match find (fun q => String.eqb (fst q) f) sigs with
      | Some (_, sg) => Some sg
      | None => None
      end
  | None => None
  end.

Section Elaboration.
Variable X : xtable.

(** ** Tipos nomeados

    A forma concreta nomeia structs e enums declarados no contrato; a anotada
    carrega a definição ([TStruct S τs], [TEnum E n]). [resolve] expande os
    nomes. O grafo de structs é acíclico (R-RECURSIVE-STRUCT): a profundidade
    de expansão é limitada pelo número de structs, e uma recursão faz a
    resolução falhar. *)

Definition find_struct (c : scontract) (x : ident) : option sstruct_decl :=
  find (fun d => String.eqb (st_name d) x) (sc_structs c).

Definition find_enum (c : scontract) (x : ident) : option senum_decl :=
  find (fun d => String.eqb (en_name d) x) (sc_enums c).

(** O tamanho de um array fixo: de 1 a [2^256 - 1] ([type/array-length-zero],
    [type/array-length-too-large]). *)
Definition len_ok (n : Z) : bool := (1 <=? n) && (n <? 2 ^ 256).

Fixpoint resolve_f (fuel : nat) (c : scontract) (t : sty) {struct fuel} : option ty :=
  match fuel with
  | O => None
  | S fuel' =>
      (fix go (t : sty) : option ty :=
         match t with
         | SyBool => Some TBool
         | SyUint n => Some (TUint n)
         | SyInt n => Some (TInt n)
         | SyBytes m => Some (TBytes m)
         | SyAddress => Some TAddress
         | SyAddrPay => Some TAddrPay
         | SyMapping SyAddrPay _ => None   (** a gramática não aceita a chave [address payable] *)
         | SyMapping k v =>
             match go k, go v with Some k', Some v' => Some (TMapping k' v') | _, _ => None end
         | SyArray t1 n =>
             if len_ok n then match go t1 with Some t' => Some (TArray t' n) | None => None end
             else None
         | SyArrayC _ _ => None   (** [scope_c] avalia o tamanho antes (F13d) *)
         | SyDArray t1 => match go t1 with Some t' => Some (TDArray t') | None => None end
         | SyMem _ => None
         | SyString => Some TString
         | SyNamed x =>
             match find_enum c x with
             | Some ed => Some (TEnum x (Z.of_nat (List.length (en_members ed))))
             | None =>
                 match find_struct c x with
                 | Some sd =>
                     match map_opt (fun p => resolve_f fuel' c (snd p)) (st_fields sd) with
                     | Some fs => Some (TStruct x fs)
                     | None => None
                     end
                 | None =>
                     if existsb (String.eqb x) (map fst X) then Some (TContract x) else None
                 end
             end
         end) t
  end.

Definition resolve (c : scontract) (t : sty) : option ty :=
  resolve_f (S (List.length (sc_structs c))) c t.

(** Tipos de locais, parâmetros e retornos: [SyMem] marca a memória, e só no
    topo do tipo. [string memory] é [TString], um tipo valor na forma
    anotada (ADR 0031); um ponteiro [string storage] não existe no MiniSol
    (R-STRING-STORAGE). *)
Definition resolve_l (c : scontract) (t : sty) : option ty :=
  match t with
  | SyMem SyString => Some TString
  | SyMem t1 => option_map TMem (resolve c t1)
  | SyString => None
  | _ => resolve c t
  end.

Definition resolve_params (c : scontract) (ps : list (ident * sty))
    : option (list (ident * ty)) :=
  map_opt (fun p => match resolve_l c (snd p) with Some t => Some (fst p, t) | None => None end) ps.

(** Posição de um nome numa lista. *)
Fixpoint index_of (x : ident) (l : list ident) : option nat :=
  match l with
  | [] => None
  | y :: l' => if String.eqb x y then Some O else option_map S (index_of x l')
  end.

(** ** Tipos de expressão

    [θ ::= τ | lit(z) | hex(z, d) | slit(s)]. Tuplas ainda não aparecem no
    fragmento. *)

Inductive cty : Type :=
| CT (t : ty)
| CL (z : Z) (h : option Z)      (** [lit(z)] se [h = None]; [hex(z, d)] se [h = Some d] *)
| CS (s : string).               (** [slit(s)] (ADR 0031) *)

(** Resultado da elaboração de uma expressão: um literal numérico (o valor
    exato), um literal de string ou uma expressão anotada com o seu tipo. *)
Inductive eres : Type :=
| RLit (z : Z) (h : option Z)
| RExp (t : ty) (e : expr)
| RStr (s : string).

Definition cty_of (r : eres) : cty :=
  match r with RLit z h => CL z h | RExp t _ => CT t | RStr s => CS s end.

(** R-LITERAL: literais e expressões literais têm [|z| < 2^512]. *)
Definition lit_ok (z : Z) : bool := Z.abs z <? 2 ^ 512.

(** Um literal hexadecimal com 39 a 41 dígitos é, no solc, um literal de
    endereço (com checksum e tipo [address]), que o MiniSol não tem: o
    elaborador o rejeita (corpus: [type/hex-address-literal.sol]). *)
Definition hex_ok (z d : Z) : bool := lit_ok z && negb ((39 <=? d) && (d <=? 41)).

(** ** Tipo móvel *)

Definition widths : list Z := map (fun i => 8 * Z.of_nat (S i)) (seq 0 32).

(** O menor [uintN] (ou [intN], se [z < 0]) que contém [z]. *)
Definition mob_lit (z : Z) : option ty :=
  if 0 <=? z then option_map TUint (find (fun n => fits_uint n z) widths)
  else option_map TInt (find (fun n => fits_int n z) widths).

(** [mob(slit(s)) = string memory], que na forma anotada é [TString]. *)
Definition mob (c : cty) : option ty :=
  match c with CT t => Some t | CL z _ => mob_lit z | CS _ => Some TString end.

(** ** Conversões implícitas [θ ⇝ τ] *)

Definition convi_ty (t1 t2 : ty) : bool :=
  match t1, t2 with
  | TUint n1, TUint n2 | TInt n1, TInt n2 | TBytes n1, TBytes n2 => n1 <=? n2
  | TAddrPay, TAddress => true                       (** CI-Pay *)
  | _, _ => ty_eqb t1 t2
  end.

(** CI-LitU, CI-LitI, CI-LitB0 e CI-HexB. *)
Definition convi_lit (z : Z) (h : option Z) (t : ty) : bool :=
  match t with
  | TUint _ | TInt _ => fits t z
  | TBytes m =>
      (z =? 0) || match h with Some d => (d =? 2 * m) && fits t z | None => false end
  | _ => false
  end.

(** O comprimento de uma string, em bytes. *)
Definition str_len (s : string) : Z := Z.of_nat (String.length s).

(** P-Str e CI-StrB: um literal de string passa para [string], se for UTF-8
    válido, e, se cabe, para [bytesM]. *)
Definition convi_str (s : string) (t : ty) : bool :=
  match t with
  | TString => utf8_ok s
  | TBytes m => str_len s <=? m
  | _ => false
  end.

Definition convi (c : cty) (t : ty) : bool :=
  match c with CT t1 => convi_ty t1 t | CL z h => convi_lit z h t | CS s => convi_str s t end.

(** ** Tipo comum *)

Definition ct (c1 c2 : cty) : option ty :=
  let second :=
    match mob c2 with
    | Some t2 => if convi c1 t2 then Some t2 else None
    | None => None
    end in
  match mob c1 with
  | Some t1 => if convi c2 t1 then Some t1 else second
  | None => second
  end.

(** [coerce r τ]: a expressão anotada de [r] no tipo [τ], quando [θ ⇝ τ]. Um
    literal vira [ELit τ z]; uma expressão de outro tipo valor ganha [EConv];
    uma expressão do próprio tipo [τ] (inclusive referência) fica como
    está. *)
(** Os bytes de [s] alinhados à esquerda em [bytesM]. *)
Definition str_word (s : string) (m : Z) : Z := str_key_go s 0 * 2 ^ (8 * (m - str_len s)).

(** O literal de string [s] no tipo [τ] ([string] ou [bytesM]). *)
Definition str_lit (s : string) (t : ty) : option expr :=
  match t with
  | TString => if utf8_ok s then Some (ELit TString (VStr s)) else None
  | TBytes m =>
      if wf_vty t && (str_len s <=? m) then Some (ELit t (VInt (str_word s m))) else None
  | _ => None
  end.

Definition coerce (r : eres) (t : ty) : option expr :=
  match r with
  | RLit z h => if wf_vty t && convi_lit z h t then Some (ELit t (VInt z)) else None
  | RExp t1 e =>
      if ty_eqb t1 t then Some e
      else if convi_ty t1 t && wf_vty t1 && wf_vty t then Some (EConv t1 t e) else None
  | RStr s => str_lit s t
  end.

(** [passa(θ, π)] (inicializadores, argumentos, construtores de struct,
    [return] e atribuições a locais e lugares em memória): além de [coerce],
    uma expressão em storage passada para o tipo em memória ganha a cópia
    explícita [EToMem] (ADR 0012). *)
Definition coerce_pass (r : eres) (t : ty) : option expr :=
  match r with
  | RExp t1 e => if ty_eqb (TMem t1) t && mem_ok t1 then Some (EToMem t1 e) else coerce r t
  | RLit _ _ | RStr _ => coerce r t
  end.

(** Gravação num alvo de tipo [τ]: além de [coerce_pass], um alvo de storage
    aceita a origem em memória do mesmo tipo (cópia de memória para storage,
    que a gravação faz). *)
Definition coerce_store (r : eres) (t : ty) : option expr :=
  match r with
  | RExp t1 e => if ty_eqb t1 (TMem t) then Some e else coerce_pass r t
  | RLit _ _ | RStr _ => coerce_pass r t
  end.

(** ** Expressões literais

    Calculadas com precisão arbitrária. [lit_bin] não calcula [z1^z2] nem
    [z1 · 2^z2] quando o resultado certamente passa de [2^512];
    [lit_fold_spec] mostra que o resultado coincide com as fórmulas da
    especificação ([lit_bin_spec]). Comparações entre literais não são
    calculadas aqui: seguem o caso geral, com o tipo comum dos tipos móveis
    (o solc rejeita [-1 < 300]). *)

Definition lit_bin (op : binop) (z1 z2 : Z) : option Z :=
  match op with
  | BAdd => Some (z1 + z2)
  | BSub => Some (z1 - z2)
  | BMul => Some (z1 * z2)
  | BDiv => if (z2 =? 0) || negb (Z.rem z1 z2 =? 0) then None else Some (Z.quot z1 z2)
  | BMod => if z2 =? 0 then None else Some (Z.rem z1 z2)
  | BExp =>
      if z2 <? 0 then None
      else if z2 <=? 512 then Some (z1 ^ z2)
      else if Z.abs z1 <=? 1 then Some (if Z.even z2 then Z.abs z1 else z1)
      else None
  | BShl =>
      if z2 <? 0 then None
      else if z1 =? 0 then Some 0
      else if z2 <? 512 then Some (z1 * 2 ^ z2) else None
  | BShr =>
      if z2 <? 0 then None
      else if z2 <? 512 then Some (z1 / 2 ^ z2)
      else Some (if z1 <? 0 then -1 else 0)
  | BBitAnd => Some (Z.land z1 z2)
  | BBitOr => Some (Z.lor z1 z2)
  | BBitXor => Some (Z.lxor z1 z2)
  | BEq | BNe | BLt | BLe | BGt | BGe => None
  end.

Definition bounded (o : option Z) : option Z :=
  match o with Some z => if lit_ok z then Some z else None | None => None end.

Definition lit_fold (op : binop) (z1 z2 : Z) : option Z := bounded (lit_bin op z1 z2).

(** [-z] e [~z = -z-1]; [!] não se aplica a literais. *)
Definition lit_un (op : unop) (z : Z) : option Z :=
  match op with
  | UNeg => bounded (Some (- z))
  | UBitNot => bounded (Some (- z - 1))
  | UNot => None
  end.

(** ** Operadores *)

Definition is_cmp (op : binop) : bool :=
  match op with BEq | BNe | BLt | BLe | BGt | BGe => true | _ => false end.

Definition is_base_op (op : binop) : bool :=
  match op with BExp | BShl | BShr => true | _ => false end.

(** [base(θ)]: um literal elevado ou deslocado por um não literal tem tipo
    [uint256] (ou [int256], se negativo). *)
Definition base (c : cty) : ty :=
  match c with
  | CT t => t
  | CL z _ => if 0 <=? z then TUint 256 else TInt 256
  | CS _ => TString
  end.

(** O segundo operando de [**], [<<] e [>>]: um [uintN], ou um literal não
    negativo, que recebe o seu tipo móvel. *)
Definition exp_operand (r : eres) : option (ty * expr) :=
  match r with
  | RLit z _ =>
      if 0 <=? z then
        match mob_lit z with Some t => Some (t, ELit t (VInt z)) | None => None end
      else None
  | RExp t e => if wf_vty t then Some (t, e) else None
  | RStr _ => None
  end.

Definition elab_un (u : bool) (op : unop) (r : eres) : option eres :=
  match r with
  | RLit z _ => match lit_un op z with Some z' => Some (RLit z' None) | None => None end
  | RExp t e =>
      match unop_ty op t with
      | Some tr => if wf_vty t then Some (RExp tr (EUn op t (mode_of u) e)) else None
      | None => None
      end
  | RStr _ => None
  end.

(** [bin(⊕, θ1, θ2)] com a anotação: entre literais, o valor calculado; em
    [**], [<<] e [>>], o tipo da base; nos demais casos, o tipo comum, com os
    dois operandos convertidos para ele. *)
(** O solc tipa [a ⊕ b] pelo operando da esquerda, e um literal não tem
    operadores com [bytesM]: um literal à esquerda de um [bytesM] é um erro,
    mesmo [0] (corpus: [type/literal-left-bytes.sol]). *)
Definition lit_left_ok (r1 : eres) (t : ty) : bool :=
  match r1, t with RLit _ _, TBytes _ | RStr _, TBytes _ => false | _, _ => true end.

Definition elab_common (u : bool) (op : binop) (r1 r2 : eres) : option eres :=
  let* t := ct (cty_of r1) (cty_of r2) in
  if negb (wf_vty t && lit_left_ok r1 t) then None else
  let* e1 := coerce r1 t in
  let* e2 := coerce r2 t in
  let* tr := binop_ty op t t in
  Some (RExp tr (EBin op t (mode_of u) e1 e2)).

Definition elab_based (u : bool) (op : binop) (r1 r2 : eres) : option eres :=
  let b := base (cty_of r1) in
  if negb (wf_vty b) then None else
  let* e1 := coerce r1 b in
  let* p := exp_operand r2 in
  let (t2, e2) := p in
  let* tr := binop_ty op b t2 in
  Some (RExp tr (EBin op b (mode_of u) e1 e2)).

Definition elab_bin (u : bool) (op : binop) (r1 r2 : eres) : option eres :=
  match r1, r2 with
  | RLit z1 _, RLit z2 _ =>
      if is_cmp op then elab_common u op r1 r2
      else match lit_fold op z1 z2 with Some z => Some (RLit z None) | None => None end
  | _, _ => if is_base_op op then elab_based u op r1 r2 else elab_common u op r1 r2
  end.

(** T-Cond: o tipo comum dos tipos móveis dos ramos, um tipo valor do
    Solidity (R-TERNARY-REF, o que exclui [string]). *)
Definition elab_cond (r0 r1 r2 : eres) : option eres :=
  let* e0 := coerce r0 TBool in
  let* m1 := mob (cty_of r1) in
  let* m2 := mob (cty_of r2) in
  let* t := ct (CT m1) (CT m2) in
  if negb (wf_wty t) then None else
  let* e1 := coerce r1 t in
  let* e2 := coerce r2 t in
  Some (RExp t (ECond e0 e1 e2)).

(** T-IdxMap, T-IdxArr e T-IdxB. [mu] é a mutabilidade dos operandos. Um
    índice literal precisa estar dentro de um array fixo (erro de compilação
    no solc). *)
Definition elab_index (r1 r2 : eres) (mu : mut) : option (eres * mut) :=
  match r1 with
  | RExp (TMapping kt vt) e1 =>
      let* e2 := coerce r2 kt in Some (RExp vt (EIndex e1 e2), mut_join mu MView)
  | RExp (TBytes m) e1 =>
      let* e2 := coerce r2 (TUint 256) in
      if wf_vty (TBytes m) && lit_index_ok m e2
      then Some (RExp (TBytes 1) (EByteAt m e1 e2), mu) else None
  | RExp (TArray et n) e1 =>
      let* e2 := coerce r2 (TUint 256) in
      if match r2 with RLit z _ => z <? n | _ => true end
      then Some (RExp et (EArrIdx e1 e2), mut_join mu MView) else None
  | RExp (TDArray et) e1 =>
      let* e2 := coerce r2 (TUint 256) in Some (RExp et (EArrIdx e1 e2), mut_join mu MView)
  | RExp (TMem (TArray et n)) e1 =>
      let* e2 := coerce r2 (TUint 256) in
      if match r2 with RLit z _ => z <? n | _ => true end
      then Some (RExp (mem_of et) (EArrIdx e1 e2), mut_join mu MPure) else None
  | RExp (TMem (TDArray et)) e1 =>
      let* e2 := coerce r2 (TUint 256) in
      Some (RExp (mem_of et) (EArrIdx e1 e2), mut_join mu MPure)
  | _ => None
  end.

(** T-Conv. Um literal só converte quando converte implicitamente, ou para
    [address] (CE-LitA), e vira um literal do tipo de destino. Um literal de
    string converte para um [bytesM] em que cabe; [string(...)] é rejeitado
    pelo parser (R-STRING). *)
Definition elab_conv (t : ty) (r : eres) : option eres :=
  if wf_vty t && negb (ty_eqb t TAddrPay) then
    match r with
    | RLit z h =>
        if convi_lit z h t || (ty_eqb t TAddress && fits TAddress z)
           || match t with TEnum _ _ => fits t z | _ => false end
        then Some (RExp t (ELit t (VInt z))) else None
    | RExp t1 e => if conv_ok t1 t && wf_vty t1 then Some (RExp t (EConv t1 t e)) else None
    | RStr s =>
        match t with
        | TBytes _ => match str_lit s t with Some e => Some (RExp t e) | None => None end
        | _ => None
        end
    end
  else None.

(** [payable(e)]: de [address], de [address payable] ou do literal 0
    ([type/payable-literal], [type/payable-from-uint160]). *)
Definition elab_payable (r : eres) : option eres :=
  match r with
  | RLit z _ => if z =? 0 then Some (RExp TAddrPay (ELit TAddrPay (VInt 0))) else None
  | RExp TAddress e => Some (RExp TAddrPay (EConv TAddress TAddrPay e))
  | RExp TAddrPay e => Some (RExp TAddrPay e)
  | RExp _ _ | RStr _ => None
  end.

(** T-MinMax: [type(T).min] e [type(T).max] têm tipo [T], inteiro ou enum. *)
Definition elab_min (t : ty) : option eres :=
  match t with
  | TEnum _ _ => if wf_ty t then Some (RExp t (ELit t (VInt 0))) else None
  | _ => if is_int t && wf_ty t then Some (RExp t (ELit t (VInt (lo t)))) else None
  end.

Definition elab_max (t : ty) : option eres :=
  match t with
  | TEnum _ n => if wf_ty t then Some (RExp t (ELit t (VInt (n - 1)))) else None
  | _ => if is_int t && wf_ty t then Some (RExp t (ELit t (VInt (hi t - 1)))) else None
  end.

(** O nome da struct de um tipo struct, em storage ou em memória. *)
Definition struct_name (t : ty) : option ident :=
  match t with
  | TStruct s _ | TMem (TStruct s _) => Some s
  | _ => None
  end.

(** O índice do campo [fl] da struct [S]. *)
Definition field_of (D : scontract) (s : ident) (fl : ident) : option nat :=
  match find_struct D s with
  | Some sd => index_of fl (map fst (st_fields sd))
  | None => None
  end.

(** [E.V]: o literal do membro [V] do enum [E]. *)
Definition elab_enum (D : scontract) (en v : ident) : option eres :=
  match find_enum D en with
  | Some ed =>
      match index_of v (en_members ed) with
      | Some j =>
          let t := TEnum en (Z.of_nat (List.length (en_members ed))) in
          if wf_ty t then Some (RExp t (ELit t (VInt (Z.of_nat j)))) else None
      | None => None
      end
  | None => None
  end.

(** ** Divisões avaliadas na compilação (ADR 0015)

    O solc avalia na compilação uma divisão ou um resto cujos dois operandos
    são formados só por literais, constantes e operadores, mesmo num bloco
    [unchecked], e rejeita o programa se o divisor é zero
    ([type/constant-division-by-zero]) ou se algum resultado intermediário não
    cabe no seu tipo ([type/constant-arith-error]). Conversões explícitas e
    [?:] não são avaliadas. Na avaliação, os deslocamentos e [~] não truncam:
    [B << 1] com [B : uint8 = 128] é um erro ([type/constant-shift-error]).

    [evaluable] reconhece esses operandos na forma concreta, com as
    constantes já substituídas ([SxConst]); [ceval] avalia a expressão
    anotada com precisão arbitrária e exige que cada resultado caiba no seu
    tipo. R-CONST-EVAL: o MiniSol avalia toda constante, mesmo as que têm
    conversões ou [?:] no inicializador, e exige que a própria divisão caiba
    no tipo ([M / -1] com [M : int8 = -128]), o que o solc não faz. *)
Fixpoint evaluable (e : sexpr) : bool :=
  match e with
  | SxNum _ | SxHex _ _ | SxConst _ _ _ => true
  | SxUn _ e1 => evaluable e1
  | SxBin _ e1 e2 => evaluable e1 && evaluable e2
  | _ => false
  end.

Definition cfit (t : ty) (z : Z) : option Z := if is_int t && fits t z then Some z else None.

(** Como [lit_bin], mas a divisão trunca, como entre valores tipados. *)
Definition cbin (op : binop) (z1 z2 : Z) : option Z :=
  match op with
  | BDiv => if z2 =? 0 then None else Some (Z.quot z1 z2)
  | _ => lit_bin op z1 z2
  end.

Fixpoint ceval (e : expr) : option Z :=
  match e with
  | ELit t (VInt z) => cfit t z
  | EConv _ t2 e1 => let* z := ceval e1 in cfit t2 z
  | EUn UNeg t _ e1 => let* z := ceval e1 in cfit t (- z)
  | EUn UBitNot t _ e1 => let* z := ceval e1 in cfit t (- z - 1)
  | EBin op t _ e1 e2 =>
      let* z1 := ceval e1 in let* z2 := ceval e2 in let* z := cbin op z1 z2 in cfit t z
  | _ => None
  end.

(** R-CONST-EVAL, segunda parte (ADR 0024). Com um divisor constante
    ([spure]: literais, constantes, operadores, conversões, [?:],
    [type(T).min/max], valores de enum e [keccak256] de expressões assim, sem
    variáveis nem chamadas), o solc
    avalia toda subexpressão maximal do dividendo formada só por literais,
    constantes e operadores ([evaluable]), em qualquer lugar dele: sob
    conversões, [?:], índices e argumentos de chamadas e ao lado de variáveis
    ([(x + 126 * CI) / 2] com [CI : int8 = -7] é rejeitado). Se o dividendo
    inteiro tem um valor, avalia também as do divisor ([2 / int8(126 * CI)]).
    Uma conversão explícita não tem valor nessa avaliação ([int8(1) / (126 *
    CI)] é aceito), nem uma constante cujo inicializador não é avaliável. O
    programa é rejeitado se algum resultado não cabe no seu tipo
    ([type/constant-arith-error-dividend], [type/constant-arith-error-divisor],
    [accept/38-constant-eval-scope], [type/constant-arith-error-keccak-divisor],
    [type/constant-arith-error-keccak-arg]). *)
Inductive cval : Type :=
| CErr                          (** erro aritmético: o solc rejeita o programa *)
| CUnk                          (** sem valor nessa avaliação *)
| CVal (z : Z) (t : option ty). (** o valor e o tipo; [None] num literal *)

Definition sty_int (t : sty) : option ty :=
  match t with SyUint n => Some (TUint n) | SyInt n => Some (TInt n) | _ => None end.

Definition cty_of_val (z : Z) (t : option ty) : cty :=
  match t with Some t' => CT t' | None => CL z None end.

Definition typed_fit (t : ty) (z : Z) : cval :=
  if is_int t && fits t z then CVal z (Some t) else CErr.

Fixpoint seval (e : sexpr) : cval :=
  match e with
  | SxNum z => CVal z None
  | SxHex z _ => CVal z None
  | SxConst _ t e1 =>
      match seval e1, sty_int t with
      | CErr, _ => CErr
      | CVal z _, Some t' => typed_fit t' z
      | _, _ => CUnk
      end
  | SxUn op e1 =>
      match seval e1, op with
      | CErr, _ => CErr
      | CVal z None, UNeg => CVal (- z) None
      | CVal z None, UBitNot => CVal (- z - 1) None
      | CVal z (Some t), UNeg => typed_fit t (- z)
      | CVal z (Some t), UBitNot => typed_fit t (- z - 1)
      | _, _ => CUnk
      end
  | SxBin op e1 e2 =>
      match seval e1, seval e2 with
      | CErr, _ | _, CErr => CErr
      | CVal z1 t1, CVal z2 t2 =>
          if is_cmp op then CUnk else
          match t1, t2 with
          | None, None => match lit_fold op z1 z2 with Some z => CVal z None | None => CErr end
          | _, _ =>
              let t := if is_base_op op then Some (base (cty_of_val z1 t1))
                       else ct (cty_of_val z1 t1) (cty_of_val z2 t2) in
              match t with
              | Some t' => match cbin op z1 z2 with Some z => typed_fit t' z | None => CErr end
              | None => CUnk
              end
          end
      | _, _ => CUnk
      end
  | _ => CUnk
  end.

(** Nenhuma subexpressão maximal avaliável de [e] dá erro. *)
Fixpoint sub_eval (e : sexpr) : bool :=
  if evaluable e then match seval e with CErr => false | _ => true end
  else
    let fix all (l : list sexpr) : bool :=
      match l with [] => true | a :: l' => sub_eval a && all l' end in
    match e with
    | SxBool _ | SxNum _ | SxHex _ _ | SxName _ | SxEnv _ | SxMin _ | SxMax _ | SxEnumVal _ _
    | SxThis | SxConst _ _ _ | SxStr _ => true
    | SxUn _ e1 | SxConv _ e1 | SxField e1 _ | SxLength e1 | SxNew _ e1 | SxPayable e1
    | SxBalance e1 => sub_eval e1
    | SxBin _ e1 e2 | SxAnd e1 e2 | SxOr e1 e2 | SxIndex e1 e2 => sub_eval e1 && sub_eval e2
    | SxCond e0 e1 e2 => sub_eval e0 && sub_eval e1 && sub_eval e2
    | SxCall _ args | SxKeccak _ args => all args
    | SxExt e0 _ ev args =>
        sub_eval e0 && match ev with Some v => sub_eval v | None => true end && all args
    end.

Fixpoint spure (e : sexpr) : bool :=
  match e with
  | SxBool _ | SxNum _ | SxHex _ _ | SxConst _ _ _ | SxMin _ | SxMax _ | SxEnumVal _ _ => true
  | SxUn _ e1 | SxConv _ e1 => spure e1
  | SxBin _ e1 e2 | SxAnd e1 e2 | SxOr e1 e2 | SxIndex e1 e2 => spure e1 && spure e2
  | SxCond e0 e1 e2 => spure e0 && spure e1 && spure e2
  | SxKeccak _ args => forallb spure args
  | _ => false
  end.

Definition div_ok (op : binop) (e1 e2 : sexpr) (r : eres) : bool :=
  match op with
  | BDiv | BMod =>
      (if evaluable e1 && evaluable e2 then
         match r with
         | RLit _ _ | RStr _ => true
         | RExp _ e => match ceval e with Some _ => true | None => false end
         end
       else true)
      && (if spure e2
          then sub_eval e1 && match seval e1 with CVal _ _ => sub_eval e2 | _ => true end
          else true)
  | _ => true
  end.

(** Um argumento de [abi.encode] ([packed = false]) ou de [abi.encodePacked]
    ([packed = true]) dentro de [keccak256] (ADR 0026): uma expressão de tipo
    valor fica com o seu tipo; um literal (ou expressão literal) tem o tipo
    móvel em [abi.encode] e é rejeitado em [abi.encodePacked], como no solc
    ([type/keccak-packed-literal]). Strings ficam de fora (R-KECCAK-VALUE). *)
Definition karg (packed : bool) (r : eres) : option (ty * expr) :=
  match r with
  | RLit z h =>
      if packed then None
      else match mob_lit z with
           | Some t => match coerce r t with Some e => Some (t, e) | None => None end
           | None => None
           end
  | RExp t e => if wf_wty t then Some (t, e) else None
  | RStr _ => None
  end.

(** [b.length] de [bytesM]: [(b == 0) ? M : M] (F13d). *)
Definition bytes_len (u : bool) (m : Z) (e1 : expr) : expr :=
  ECond (EBin BEq (TBytes m) (mode_of u) e1 (ELit (TBytes m) (VInt 0)))
        (ELit (TUint 8) (VInt m)) (ELit (TUint 8) (VInt m)).

(** ** Relação de elaboração de expressões: [elab_e D C unck Γ e r μ]

    [C] dá os tipos das variáveis de estado e as assinaturas das funções; na
    elaboração de um contrato, é o seu cabeçalho ([header]). *)

(** A assinatura de [D.f] vista do contrato [C]: parâmetros e retornos
    admissíveis. Desde a F13c (ADR 0033), structs e enums têm nome canônico
    em todo o programa ([scope_c]), e uma assinatura de outro contrato pode
    usá-los. *)
Definition ext_ok (C : contract) (d : ident) (ps rs : list ty) : bool :=
  forallb decl0_ok ps && forallb decl0_ok rs.

Inductive elab_e (D : scontract) (C : contract) (u : bool) (G : tenv) : sexpr -> eres -> mut -> Prop :=
| EL_Bool : forall b,
    elab_e D C u G (SxBool b) (RExp TBool (ELit TBool (VBool b))) MPure
| EL_Num : forall z,
    lit_ok z = true ->
    elab_e D C u G (SxNum z) (RLit z None) MPure
| EL_Hex : forall z d,
    hex_ok z d = true ->
    elab_e D C u G (SxHex z d) (RLit z (Some d)) MPure
| EL_Str : forall s,
    elab_e D C u G (SxStr s) (RStr s) MPure
| EL_Local : forall x t,
    SMap.get G x = Some t ->
    elab_e D C u G (SxName x) (RExp t (EVar x)) MPure
| EL_State : forall x vd,
    SMap.get G x = None ->
    find_var (c_vars C) x = Some vd ->
    elab_e D C u G (SxName x) (RExp (vd_type vd) (EState x)) MView
| EL_Env : forall a,
    elab_e D C u G (SxEnv a) (RExp (env_ty a) (EEnv a)) MView
| EL_Un : forall op e r r' mu,
    elab_e D C u G e r mu ->
    elab_un u op r = Some r' ->
    elab_e D C u G (SxUn op e) r' mu
| EL_Bin : forall op e1 e2 r1 r2 r mu1 mu2,
    elab_e D C u G e1 r1 mu1 ->
    elab_e D C u G e2 r2 mu2 ->
    elab_bin u op r1 r2 = Some r ->
    div_ok op e1 e2 r = true ->
    elab_e D C u G (SxBin op e1 e2) r (mut_join mu1 mu2)
| EL_And : forall e1 e2 r1 r2 e1' e2' mu1 mu2,
    elab_e D C u G e1 r1 mu1 ->
    elab_e D C u G e2 r2 mu2 ->
    coerce r1 TBool = Some e1' ->
    coerce r2 TBool = Some e2' ->
    elab_e D C u G (SxAnd e1 e2) (RExp TBool (EAnd e1' e2')) (mut_join mu1 mu2)
| EL_Or : forall e1 e2 r1 r2 e1' e2' mu1 mu2,
    elab_e D C u G e1 r1 mu1 ->
    elab_e D C u G e2 r2 mu2 ->
    coerce r1 TBool = Some e1' ->
    coerce r2 TBool = Some e2' ->
    elab_e D C u G (SxOr e1 e2) (RExp TBool (EOr e1' e2')) (mut_join mu1 mu2)
| EL_Cond : forall e0 e1 e2 r0 r1 r2 r mu0 mu1 mu2,
    elab_e D C u G e0 r0 mu0 ->
    elab_e D C u G e1 r1 mu1 ->
    elab_e D C u G e2 r2 mu2 ->
    elab_cond r0 r1 r2 = Some r ->
    elab_e D C u G (SxCond e0 e1 e2) r (mut_join (mut_join mu0 mu1) mu2)
| EL_Index : forall e1 e2 r1 r2 r mu1 mu2 mu,
    elab_e D C u G e1 r1 mu1 ->
    elab_e D C u G e2 r2 mu2 ->
    elab_index r1 r2 (mut_join mu1 mu2) = Some (r, mu) ->
    elab_e D C u G (SxIndex e1 e2) r mu
| EL_Conv : forall st t e r r' mu,
    resolve D st = Some t ->
    elab_e D C u G e r mu ->
    elab_conv t r = Some r' ->
    elab_e D C u G (SxConv st e) r' mu
| EL_Min : forall st t r,
    resolve D st = Some t ->
    elab_min t = Some r ->
    elab_e D C u G (SxMin st) r MPure
| EL_Max : forall st t r,
    resolve D st = Some t ->
    elab_max t = Some r ->
    elab_e D C u G (SxMax st) r MPure
| EL_Field : forall e fl t s e1 mu i ft,
    elab_e D C u G e (RExp t e1) mu ->
    struct_name t = Some s ->
    field_of D s fl = Some i ->
    field_ty t i = Some ft ->
    elab_e D C u G (SxField e fl) (RExp ft (EField e1 i)) (mut_join mu (loc_mut t))
| EL_EnumVal : forall en v r,
    elab_enum D en v = Some r ->
    elab_e D C u G (SxEnumVal en v) r MPure
| EL_Length : forall e t e1 mu et,
    elab_e D C u G e (RExp t e1) mu ->
    elem_ty t = Some et ->
    elab_e D C u G (SxLength e) (RExp (TUint 256) (ELength e1)) (mut_join mu (loc_mut t))
(** [e.length] e [e.balance] sobre uma struct com um campo desse nome: o
    parser lê [e.length] e [e.balance] sempre como [SxLength] e [SxBalance],
    porque o tipo de [e] só é conhecido aqui (ADR 0022). *)
| EL_LengthField : forall e t s e1 mu i ft,
    elab_e D C u G e (RExp t e1) mu ->
    elem_ty t = None ->
    struct_name t = Some s ->
    field_of D s "length"%string = Some i ->
    field_ty t i = Some ft ->
    elab_e D C u G (SxLength e) (RExp ft (EField e1 i)) (mut_join mu (loc_mut t))
(** [b.length] de [bytesM] (F13d, ADR 0034): o solc avalia [b], com os
    efeitos e os reverts dele [Arithmetic: test_bytesLengthEvaluatesOperand], e dá [M]. A
    forma anotada não tem uma expressão para isso: [bytes_len] avalia [b] uma
    vez numa comparação que não falha e dá [M] nos dois ramos. *)
| EL_LengthBytes : forall e m e1 mu,
    elab_e D C u G e (RExp (TBytes m) e1) mu ->
    valid_bytes m = true ->
    elab_e D C u G (SxLength e) (RExp (TUint 8) (bytes_len u m e1)) mu
| EL_Call : forall f args fd y t args' mu,
    find_fun (c_funs C) f = Some fd ->
    ext_only (fd_vis fd) = false ->
    fd_rets fd = [(y, t)] ->
    elab_as D C u G args (map snd (fd_params fd)) args' mu ->
    elab_e D C u G (SxCall f args) (RExp t (ECall f args')) (mut_join mu (mut_of (fd_mut fd)))
(** Construtor de struct: o nome não é de função (nomes de tipos e de membros
    são distintos), e os argumentos passam para os tipos dos campos em
    memória. *)
| EL_Struct : forall s fs args args' mu,
    find_fun (c_funs C) s = None ->
    resolve D (SyNamed s) = Some (TStruct s fs) ->
    mem_ok (TStruct s fs) = true ->
    elab_as D C u G args (map mem_of fs) args' mu ->
    elab_e D C u G (SxCall s args) (RExp (TMem (TStruct s fs)) (EStruct (TStruct s fs) args')) mu
| EL_New : forall st et e r e' mu,
    resolve D st = Some et ->
    mem_ok (TDArray et) = true ->
    elab_e D C u G e r mu ->
    coerce r (TUint 256) = Some e' ->
    elab_e D C u G (SxNew st e) (RExp (TMem (TDArray et)) (ENew et e')) mu
(** Constante substituída: a expressão dela, convertida implicitamente para o
    tipo declarado. Não é um literal, mesmo que a expressão seja. *)
| EL_Const : forall x st t e r e' mu,
    resolve D st = Some t ->
    elab_e D C u G e r mu ->
    coerce r t = Some e' ->
    elab_e D C u G (SxConst x st e) (RExp t e') mu
| EL_Payable : forall e r r' mu,
    elab_e D C u G e r mu ->
    elab_payable r = Some r' ->
    elab_e D C u G (SxPayable e) r' mu
(** T-Bal: o saldo de um [address] (um [address payable] converte
    implicitamente); ler um saldo é [view]. *)
| EL_Balance : forall e r e' mu,
    elab_e D C u G e r mu ->
    coerce r TAddress = Some e' ->
    elab_e D C u G (SxBalance e) (RExp (TUint 256) (EBalance e')) (mut_join mu MView)
| EL_BalanceField : forall e t s e1 mu i ft,
    elab_e D C u G e (RExp t e1) mu ->
    coerce (RExp t e1) TAddress = None ->
    struct_name t = Some s ->
    field_of D s "balance"%string = Some i ->
    field_ty t i = Some ft ->
    elab_e D C u G (SxBalance e) (RExp ft (EField e1 i)) (mut_join mu (loc_mut t))
(** [this] tem o tipo do contrato; o valor é [address(this)]. *)
| EL_This :
    elab_e D C u G SxThis
      (RExp (TContract (c_name C)) (EConv TAddress (TContract (c_name C)) (EEnv EvThis))) MView
(** T-Ext: a assinatura vem da interface externa do tipo do alvo; os
    argumentos passam para os tipos dos parâmetros, e o valor, para
    [uint256]. *)
| EL_Ext : forall e0 f args d e0' mu0 ps rs m args' mua t,
    elab_e D C u G e0 (RExp (TContract d) e0') mu0 ->
    find_x X d f = Some (ps, rs, m) ->
    ext_ok C d ps rs = true ->
    elab_as D C u G args ps args' mua ->
    rs = [t] ->
    elab_e D C u G (SxExt e0 f None args) (RExp t (EExt e0' f ps rs m None args'))
      (mut_join (mut_join mu0 (mut_join MPure mua)) (mut_of m))
| EL_ExtV : forall e0 f e1 args d e0' mu0 ps rs r1 mu1 e1' args' mua t,
    elab_e D C u G e0 (RExp (TContract d) e0') mu0 ->
    find_x X d f = Some (ps, rs, Payable) ->
    ext_ok C d ps rs = true ->
    elab_e D C u G e1 r1 mu1 ->
    coerce r1 (TUint 256) = Some e1' ->
    elab_as D C u G args ps args' mua ->
    rs = [t] ->
    elab_e D C u G (SxExt e0 f (Some e1) args)
      (RExp t (EExt e0' f ps rs Payable (Some e1') args'))
      (mut_join (mut_join mu0 (mut_join mu1 mua)) (mut_of Payable))
(** T-Keccak (ADR 0026): os tipos dos argumentos são os de [karg]. *)
| EL_Keccak : forall p args ts args' mu,
    elab_ks D C u G p args ts args' mu ->
    elab_e D C u G (SxKeccak p args) (RExp (TBytes 32) (EKeccak p ts args')) mu

(** Argumentos convertidos para os tipos dos parâmetros ([θ ⊳ π]). *)
with elab_as (D : scontract) (C : contract) (u : bool) (G : tenv)
  : list sexpr -> list ty -> list expr -> mut -> Prop :=
| ELA_Nil : elab_as D C u G [] [] [] MPure
| ELA_Cons : forall e es t ts r e' es' mu1 mu2,
    elab_e D C u G e r mu1 ->
    coerce_pass r t = Some e' ->
    elab_as D C u G es ts es' mu2 ->
    elab_as D C u G (e :: es) (t :: ts) (e' :: es') (mut_join mu1 mu2)

(** Argumentos de [keccak256(abi.encode*(...))], com os seus tipos. *)
with elab_ks (D : scontract) (C : contract) (u : bool) (G : tenv)
  : bool -> list sexpr -> list ty -> list expr -> mut -> Prop :=
| ELK_Nil : forall p, elab_ks D C u G p [] [] [] MPure
| ELK_Cons : forall p e es r t e' ts es' mu1 mu2,
    elab_e D C u G e r mu1 ->
    karg p r = Some (t, e') ->
    elab_ks D C u G p es ts es' mu2 ->
    elab_ks D C u G p (e :: es) (t :: ts) (e' :: es') (mut_join mu1 mu2).

Scheme elab_e_mut := Induction for elab_e Sort Prop
with elab_as_mut := Induction for elab_as Sort Prop
with elab_ks_mut := Induction for elab_ks Sort Prop.
Combined Scheme elab_mutind from elab_e_mut, elab_as_mut, elab_ks_mut.

(** Elaboração de uma expressão num contexto que espera o tipo [τ]. *)
Definition elab_to_rel (D : scontract) (C : contract) (u : bool) (G : tenv) (e : sexpr) (t : ty)
    (e' : expr) : Prop :=
  exists r mu, elab_e D C u G e r mu /\ coerce_pass r t = Some e'.

(** Elaboração de uma origem gravada num alvo de storage de tipo [τ]. *)
Definition elab_store_rel (D : scontract) (C : contract) (u : bool) (G : tenv) (e : sexpr)
    (t : ty) (e' : expr) : Prop :=
  exists r mu, elab_e D C u G e r mu /\ coerce_store r t = Some e'.

(** A mensagem de [require] ou [revert], convertida para [string]. *)
Definition elab_msg_rel (D : scontract) (C : contract) (u : bool) (G : tenv) (m : option sexpr)
    (m' : option expr) : Prop :=
  match m, m' with
  | None, None => True
  | Some e, Some e' => elab_to_rel D C u G e TString e'
  | _, _ => False
  end.

(** ** Elaboração de comandos: [elab_s D C κ Γ s s' Γ']

    [Γ'] acrescenta as declarações, como em [wt_stmt]. [lv op= e] vira
    [lv := lv op e] (seção "Elaboração", item 2). *)

(** Chamada de baixo nível e [try] (ADR 0019). *)
Definition lt_env (G : tenv) (k : ltarget) : tenv :=
  match k with LtDecl x => SMap.set G x TBool | _ => G end.

(** A chamada de baixo nível anotada. Com [(x, ) = a.call(...)] e [x] uma
    variável de estado (F13d, ADR 0034), o resultado vai para uma local
    oculta, gravada em [x] depois da chamada, como no solc [Calls:
    test_lowLevelStateTarget]. *)
Definition low_stmt (G : tenv) (k : ltarget) (ea ev : expr) : stmt :=
  match k with
  | LtSet x =>
      match SMap.get G x with
      | Some _ => SLow k ea ev
      | None => SBlock [SLow (LtDecl "#ok"%string) ea ev; SAssign (EState x) (EVar "#ok"%string)]
      end
  | _ => SLow k ea ev
  end.

Fixpoint tys_eqb (l1 l2 : list ty) : bool :=
  match l1, l2 with
  | [], [] => true
  | t1 :: l1', t2 :: l2' => ty_eqb t1 t2 && tys_eqb l1' l2'
  | _, _ => false
  end.

(** Os tipos de [returns] de um [try] são idênticos aos retornos do chamado,
    sem conversão implícita ([type/try-returns-type]). *)
Definition try_rets_ok (D : scontract) (rets : list (option ident * sty)) (rs : list ty) : bool :=
  match rets with
  | [] => true
  | _ => match map_opt (fun p => resolve_l D (snd p)) rets with
         | Some ts => tys_eqb ts rs
         | None => false
         end
  end.

Definition sopt_body (o : option (list sstmt)) : list sstmt :=
  match o with Some b => b | None => [] end.

Definition spbody (o : option (option ident * list sstmt)) : list sstmt :=
  match o with Some (_, b) => b | None => [] end.

Definition spbind (G : tenv) (o : option (option ident * list sstmt)) : tenv :=
  match o with Some (Some x, _) => SMap.set G x (TUint 256) | _ => G end.

(** A cláusula [Error] liga a mensagem a [string] (ADR 0031). *)
Definition sebind (G : tenv) (o : option (option ident * list sstmt)) : tenv :=
  match o with Some (Some x, _) => SMap.set G x TString | _ => G end.

Definition oput {A : Type} (o : option A) (b : list stmt) : option (list stmt) :=
  match o with Some _ => Some b | None => None end.

Definition pput (o : option (option ident * list sstmt)) (b : list stmt)
    : option (option ident * list stmt) :=
  match o with Some (x, _) => Some (x, b) | None => None end.

(** Tipo de contrato: alvo de [c.push(...)] e [c.pop()] lidos como chamadas externas. *)
Definition is_cty (t : ty) : bool :=
  match t with TContract _ => true | _ => false end.

(** Números em decimal, para nomes ocultos. *)
Definition digit (d : nat) : string :=
  match d with
  | 0%nat => "0" | 1%nat => "1" | 2%nat => "2" | 3%nat => "3" | 4%nat => "4"
  | 5%nat => "5" | 6%nat => "6" | 7%nat => "7" | 8%nat => "8" | _ => "9"
  end%string.

Fixpoint nat_str_aux (fuel n : nat) (acc : string) : string :=
  match fuel with
  | O => acc
  | S f =>
      let acc' := String.append (digit (Nat.modulo n 10%nat)) acc in
      match Nat.div n 10%nat with
      | O => acc'
      | q => nat_str_aux f q acc'
      end
  end.

Definition nat_str (n : nat) : string := nat_str_aux (S n) n EmptyString.

(** ** Tuplas (F13b, ADR 0032)

    A desestruturação e o [return] de tupla não têm forma anotada própria.
    Os componentes de uma tupla [(e1, ..., en)] à direita de uma atribuição
    ou de um [return] vão para locais ocultas [#t_i], todos antes de qualquer
    gravação, num bloco que depois grava cada local no seu alvo. Uma chamada
    com vários retornos liga os retornos às locais ocultas ([SCall] e [SExt]
    com nomes). Numa declaração, os componentes de uma tupla viram
    declarações em sequência: são elaborados no ambiente anterior, então
    nenhum vê as variáveis novas, e o grupo não ordenado obedece a
    R-EFFECTS; os retornos de uma chamada vão para [#d.x] e são convertidos
    na declaração de [x]. Um componente omitido de uma tupla é avaliado numa
    local oculta do seu tipo móvel. *)

Definition tmp (i : nat) : ident := String.append "#t" (nat_str i).
Definition dtmp (x : ident) : ident := String.append "#d." x.

(** R-TUPLE-REF: numa atribuição a partir de uma tupla, os componentes são
    de tipo valor, sem [string]. *)
Definition word_res (r : eres) : bool :=
  match r with RLit _ _ => true | RExp t _ => is_word t | RStr _ => false end.

(** O tipo da local de cada componente: o do alvo ou, num componente
    omitido, o tipo móvel. *)
Fixpoint tup_tys (ots : list (option ty)) (rs : list eres) : option (list ty) :=
  match ots, rs with
  | [], [] => Some []
  | ot :: ots', r :: rs' =>
      match match ot with Some t => Some t | None => mob (cty_of r) end, tup_tys ots' rs' with
      | Some t, Some ts => Some (t :: ts)
      | _, _ => None
      end
  | _, _ => None
  end.

Fixpoint pass_all (rs : list eres) (ts : list ty) : option (list expr) :=
  match rs, ts with
  | [], [] => Some []
  | r :: rs', t :: ts' =>
      match coerce_pass r t, pass_all rs' ts' with
      | Some e, Some es => Some (e :: es)
      | _, _ => None
      end
  | _, _ => None
  end.

Fixpoint tmp_decls (i : nat) (ts : list ty) (es : list expr) : list stmt :=
  match ts, es with
  | t :: ts', e :: es' => SDecl t (tmp i) (Some e) :: tmp_decls (S i) ts' es'
  | _, _ => []
  end.

Fixpoint tmp_binds (i : nat) (xs : list (option ident)) : list (option ident) :=
  match xs with
  | [] => []
  | Some _ :: xs' => Some (tmp i) :: tmp_binds (S i) xs'
  | None :: xs' => None :: tmp_binds (S i) xs'
  end.

(** A gravação de cada local oculta [#t_i], de tipo [s_i], no seu alvo. *)
Fixpoint tup_stores (i : nat) (tgts : list (option (expr * ty))) (srcs : list ty)
    : option (list stmt) :=
  match tgts, srcs with
  | [], [] => Some []
  | Some (lv, t) :: tgts', s :: srcs' =>
      match coerce_store (RExp s (EVar (tmp i))) t, tup_stores (S i) tgts' srcs' with
      | Some e, Some ss => Some (SAssign lv e :: ss)
      | _, _ => None
      end
  | None :: tgts', _ :: srcs' => tup_stores (S i) tgts' srcs'
  | _, _ => None
  end.

(** Os componentes formam um grupo não ordenado (R-EFFECTS). *)
Definition group_all (C : contract) (es : list expr) : bool :=
  group_ok C es && forallb (effects_ok C) es.

Definition assign_list (C : contract) (tgts : list (option (expr * ty))) (rs : list eres)
    : option stmt :=
  if forallb word_res rs then
    match tup_tys (map (option_map snd) tgts) rs with
    | Some ts =>
        match pass_all rs ts, tup_stores 0 tgts ts with
        | Some es, Some ss =>
            if group_all C es then Some (SBlock (tmp_decls 0 ts es ++ ss)) else None
        | _, _ => None
        end
    | None => None
    end
  else None.

Definition assign_call (s : stmt) (tgts : list (option (expr * ty))) (rts : list ty) : option stmt :=
  match tup_stores 0 tgts rts with Some ss => Some (SBlock (s :: ss)) | None => None end.

Definition ret_tgts (rets : list (ident * ty)) : list (option (expr * ty)) :=
  map (fun p => Some (EVar (fst p), snd p)) rets.

Definition ret_binds (rets : list (ident * ty)) : list (option ident) :=
  tmp_binds 0 (map (fun p => Some (fst p)) rets).

Definition return_list (C : contract) (rets : list (ident * ty)) (rs : list eres) : option stmt :=
  match pass_all rs (map snd rets), tup_stores 0 (ret_tgts rets) (map snd rets) with
  | Some es, Some ss =>
      if group_all C es then Some (SBlock (tmp_decls 0 (map snd rets) es ++ ss ++ [SReturn None]))
      else None
  | _, _ => None
  end.

Definition return_call (s : stmt) (rets : list (ident * ty)) (rts : list ty) : option stmt :=
  match tup_stores 0 (ret_tgts rets) rts with
  | Some ss => Some (SBlock (s :: ss ++ [SReturn None]))
  | None => None
  end.

Fixpoint list_decls (ds : list (option (ident * ty))) (ts : list ty) (es : list expr) : list stmt :=
  match ds, ts, es with
  | Some (x, t) :: ds', _ :: ts', e :: es' => SDecl t x (Some e) :: list_decls ds' ts' es'
  | None :: ds', t :: ts', e :: es' => SBlock [SDecl t (tmp 0) (Some e)] :: list_decls ds' ts' es'
  | _, _, _ => []
  end.

Definition decl_list (C : contract) (ds : list (option (ident * ty))) (rs : list eres)
    : option (list stmt) :=
  match tup_tys (map (option_map snd) ds) rs with
  | Some ts =>
      match pass_all rs ts with
      | Some es => if group_all C es then Some (list_decls ds ts es) else None
      | None => None
      end
  | None => None
  end.

Fixpoint call_decls (ds : list (option (ident * ty))) (rts : list ty) : option (list stmt) :=
  match ds, rts with
  | [], [] => Some []
  | Some (x, t) :: ds', rt :: rts' =>
      match coerce_pass (RExp rt (EVar (dtmp x))) t, call_decls ds' rts' with
      | Some e, Some ss => Some (SDecl t x (Some e) :: ss)
      | _, _ => None
      end
  | None :: ds', _ :: rts' => call_decls ds' rts'
  | _, _ => None
  end.

Definition dbinds (ds : list (option (ident * ty))) : list (option ident) :=
  map (option_map (fun p => dtmp (fst p))) ds.

Fixpoint decl_env (G : tenv) (ds : list (option (ident * ty))) : tenv :=
  match ds with
  | [] => G
  | Some (x, t) :: ds' => decl_env (SMap.set G x t) ds'
  | None :: ds' => decl_env G ds'
  end.

Definition resolve_ds (D : scontract) (ds : list (option (ident * sty)))
    : option (list (option (ident * ty))) :=
  map_opt (fun o => match o with
                    | None => Some None
                    | Some (x, st) => match resolve_l D st with
                                      | Some t => Some (Some (x, t))
                                      | None => None
                                      end
                    end) ds.

(** O alvo de uma atribuição com desestruturação: um nome de variável. *)
Definition tgt_rel (D : scontract) (C : contract) (u : bool) (G : tenv) (o : option ident)
    (p : option (expr * ty)) : Prop :=
  match o, p with
  | None, None => True
  | Some x, Some (lv, t) => exists mu, elab_e D C u G (SxName x) (RExp t lv) mu
  | _, _ => False
  end.

(** Uma chamada com vários retornos ligados a [xs]: o comando e os tipos dos
    retornos. *)
Inductive elab_tc (D : scontract) (C : contract) (u : bool) (G : tenv)
    : sexpr -> list (option ident) -> stmt -> list ty -> Prop :=
| ETC_Call : forall f args xs fd args' mu,
    find_fun (c_funs C) f = Some fd ->
    elab_as D C u G args (map snd (fd_params fd)) args' mu ->
    elab_tc D C u G (SxCall f args) xs (SCall f args' xs) (map snd (fd_rets fd))
| ETC_Ext : forall e0 f args xs d e0' mu0 ps rs m args' mua,
    elab_e D C u G e0 (RExp (TContract d) e0') mu0 ->
    find_x X d f = Some (ps, rs, m) ->
    ext_ok C d ps rs = true ->
    elab_as D C u G args ps args' mua ->
    elab_tc D C u G (SxExt e0 f None args) xs (SExt e0' f ps rs m None args' xs) rs
| ETC_ExtV : forall e0 f e1 args xs d e0' mu0 ps rs r1 mu1 e1' args' mua,
    elab_e D C u G e0 (RExp (TContract d) e0') mu0 ->
    find_x X d f = Some (ps, rs, Payable) ->
    ext_ok C d ps rs = true ->
    elab_e D C u G e1 r1 mu1 ->
    coerce r1 (TUint 256) = Some e1' ->
    elab_as D C u G args ps args' mua ->
    elab_tc D C u G (SxExt e0 f (Some e1) args) xs (SExt e0' f ps rs Payable (Some e1') args' xs) rs.

(** A declaração com desestruturação: uma lista de comandos (a elaboração
    de uma sequência a trata à parte). *)
Inductive elab_dt (D : scontract) (C : contract) (u : bool) (G : tenv)
    : list (option (ident * sty)) -> stup -> list stmt -> tenv -> Prop :=
| EDT_List : forall ds es ds' rs ss,
    resolve_ds D ds = Some ds' ->
    Forall2 (fun e r => exists mu, elab_e D C u G e r mu) es rs ->
    decl_list C ds' rs = Some ss ->
    elab_dt D C u G ds (TuList es) ss (decl_env G ds')
| EDT_Call : forall ds e ds' s rts ss,
    resolve_ds D ds = Some ds' ->
    elab_tc D C u G e (dbinds ds') s rts ->
    call_decls ds' rts = Some ss ->
    elab_dt D C u G ds (TuCall e) (s :: ss) (decl_env G ds').

Inductive elab_s (D : scontract) (C : contract) : kctx -> tenv -> sstmt -> stmt -> tenv -> Prop :=
| ES_Decl0 : forall k G st t x,
    resolve_l D st = Some t ->
    elab_s D C k G (SsDecl st x None) (SDecl t x None) (SMap.set G x t)
| ES_Decl : forall k G st t x e e',
    resolve_l D st = Some t ->
    elab_to_rel D C (k_unck k) G e t e' ->
    elab_s D C k G (SsDecl st x (Some e)) (SDecl t x (Some e')) (SMap.set G x t)
| ES_Assign : forall k G lv e lv' t mu e',
    elab_e D C (k_unck k) G lv (RExp t lv') mu ->
    elab_store_rel D C (k_unck k) G e t e' ->
    elab_s D C k G (SsAssign lv e) (SAssign lv' e') G
(** [lv op= e] (ADR 0027): elaborado como [lv op e] no tipo de [lv], e a
    operação anotada vai para [SOpAssign], que avalia [e] antes do lugar. *)
| ES_OpAssign : forall k G op lv e lv' t mu op' t' m l e2,
    elab_e D C (k_unck k) G lv (RExp t lv') mu ->
    elab_to_rel D C (k_unck k) G (SxBin op lv e) t (EBin op' t' m l e2) ->
    elab_s D C k G (SsOpAssign op lv e) (SOpAssign op' t' m l e2) G
| ES_Call : forall k G f args fd args' mu,
    find_fun (c_funs C) f = Some fd ->
    elab_as D C (k_unck k) G args (map snd (fd_params fd)) args' mu ->
    elab_s D C k G (SsCall f args) (SCall f args' []) G
| ES_Block : forall k G ss ss' G',
    elab_ss D C k G ss ss' G' ->
    elab_s D C k G (SsBlock ss) (SBlock ss') G
| ES_Unchecked : forall k G ss ss' G',
    elab_ss D C (set_unck k) G ss ss' G' ->
    elab_s D C k G (SsUnchecked ss) (SUnchecked ss') G
| ES_If : forall k G e e' s1 s1' G1 s2 s2' G2,
    elab_to_rel D C (k_unck k) G e TBool e' ->
    elab_s D C k G s1 s1' G1 ->
    elab_s D C k G s2 s2' G2 ->
    elab_s D C k G (SsIf e s1 s2) (SIf e' s1' s2') G
| ES_While : forall k G e e' s s' G1,
    elab_to_rel D C (k_unck k) G e TBool e' ->
    elab_s D C (set_loop k) G s s' G1 ->
    elab_s D C k G (SsWhile e s) (SWhile e' s') G
| ES_Break : forall k G, elab_s D C k G SsBreak SBreak G
| ES_Continue : forall k G, elab_s D C k G SsContinue SContinue G
(** [return;] só numa função sem retornos ([type/return-without-values]). *)
| ES_Return0 : forall k G, k_rets k = [] -> elab_s D C k G (SsReturn None) (SReturn None) G
| ES_Return : forall k G y t e e',
    k_rets k = [(y, t)] ->
    elab_to_rel D C (k_unck k) G e t e' ->
    elab_s D C k G (SsReturn (Some e)) (SReturn (Some e')) G
| ES_Require : forall k G e e' m m',
    elab_to_rel D C (k_unck k) G e TBool e' ->
    elab_msg_rel D C (k_unck k) G m m' ->
    elab_s D C k G (SsRequire e m) (SRequire e' m') G
| ES_Revert : forall k G m m',
    elab_msg_rel D C (k_unck k) G m m' ->
    elab_s D C k G (SsRevert m) (SRevert m') G
| ES_Assert : forall k G e e',
    elab_to_rel D C (k_unck k) G e TBool e' ->
    elab_s D C k G (SsAssert e) (SAssert e') G
| ES_Delete : forall k G lv t lv' mu,
    elab_e D C (k_unck k) G lv (RExp t lv') mu ->
    elab_s D C k G (SsDelete lv) (SDelete lv') G
| ES_Push0 : forall k G lv t lv' mu,
    elab_e D C (k_unck k) G lv (RExp t lv') mu ->
    is_cty t = false ->
    elab_s D C k G (SsPush lv None) (SPush lv' None) G
| ES_Push : forall k G lv t lv' mu et e e',
    elab_e D C (k_unck k) G lv (RExp t lv') mu ->
    elem_ty t = Some et ->
    elab_store_rel D C (k_unck k) G e et e' ->
    elab_s D C k G (SsPush lv (Some e)) (SPush lv' (Some e')) G
| ES_Pop : forall k G lv t lv' mu,
    elab_e D C (k_unck k) G lv (RExp t lv') mu ->
    is_cty t = false ->
    elab_s D C k G (SsPop lv) (SPop lv') G
(** [c.push(...)] e [c.pop()] com [c] de tipo contrato são chamadas externas:
    o parser os lê sempre como [SsPush] e [SsPop] (ADR 0022). *)
| ES_Push0Ext : forall k G lv d lv' mu s',
    elab_e D C (k_unck k) G lv (RExp (TContract d) lv') mu ->
    elab_s D C k G (SsExt lv "push"%string None []) s' G ->
    elab_s D C k G (SsPush lv None) s' G
| ES_PushExt : forall k G lv e d lv' mu s',
    elab_e D C (k_unck k) G lv (RExp (TContract d) lv') mu ->
    elab_s D C k G (SsExt lv "push"%string None [e]) s' G ->
    elab_s D C k G (SsPush lv (Some e)) s' G
| ES_PopExt : forall k G lv d lv' mu s',
    elab_e D C (k_unck k) G lv (RExp (TContract d) lv') mu ->
    elab_s D C k G (SsExt lv "pop"%string None []) s' G ->
    elab_s D C k G (SsPop lv) s' G
| ES_Emit : forall k G ev args ed args' mu,
    find_event (c_events C) ev = Some ed ->
    elab_as D C (k_unck k) G args (map fst (ev_params ed)) args' mu ->
    elab_s D C k G (SsEmit ev args) (SEmit ev args') G
| ES_RevertErr : forall k G er args ed args' mu,
    find_error (c_errors C) er = Some ed ->
    elab_as D C (k_unck k) G args (er_params ed) args' mu ->
    elab_s D C k G (SsRevertErr er args) (SRevertErr er args') G
| ES_RequireErr : forall k G e e' er args ed args' mu,
    elab_to_rel D C (k_unck k) G e TBool e' ->
    find_error (c_errors C) er = Some ed ->
    elab_as D C (k_unck k) G args (er_params ed) args' mu ->
    elab_s D C k G (SsRequireErr e er args) (SRequireErr e' er args') G
(** Instância de modificador e [_] (ADR 0016): os argumentos se elaboram no
    contexto do ponto de aplicação; o corpo, com [κ = mod]; o [_], no
    contexto da função. *)
| ES_Mod : forall k G sps ps args args' mu body body' G',
    resolve_params D sps = Some ps ->
    elab_as D C (k_unck k) G args (map snd ps) args' mu ->
    elab_ss D C (kmod k) (tenv_of G ps) body body' G' ->
    elab_s D C k G (SsMod sps args body) (SMod ps args' body') G
| ES_Place : forall k G ss rs c ss' G',
    k_mod k = Some (rs, c) ->
    elab_ss D C (kplace rs c) G ss ss' G' ->
    elab_s D C k G (SsPlace ss) (SPlace ss') G
| ES_Ext : forall k G e0 f args d e0' mu0 ps rs m args' mua,
    elab_e D C (k_unck k) G e0 (RExp (TContract d) e0') mu0 ->
    find_x X d f = Some (ps, rs, m) ->
    ext_ok C d ps rs = true ->
    elab_as D C (k_unck k) G args ps args' mua ->
    elab_s D C k G (SsExt e0 f None args) (SExt e0' f ps rs m None args' []) G
| ES_ExtV : forall k G e0 f e1 args d e0' mu0 ps rs r1 mu1 e1' args' mua,
    elab_e D C (k_unck k) G e0 (RExp (TContract d) e0') mu0 ->
    find_x X d f = Some (ps, rs, Payable) ->
    ext_ok C d ps rs = true ->
    elab_e D C (k_unck k) G e1 r1 mu1 ->
    coerce r1 (TUint 256) = Some e1' ->
    elab_as D C (k_unck k) G args ps args' mua ->
    elab_s D C k G (SsExt e0 f (Some e1) args) (SExt e0' f ps rs Payable (Some e1') args' []) G
| ES_Low : forall k G kt ea ra mua ea',
    elab_e D C (k_unck k) G ea ra mua ->
    coerce ra TAddress = Some ea' ->
    elab_s D C k G (SsLow kt ea None) (low_stmt G kt ea' (ELit (TUint 256) (VInt 0))) (lt_env G kt)
| ES_LowV : forall k G kt ea ra mua ea' e1 r1 mu1 e1',
    elab_e D C (k_unck k) G ea ra mua ->
    coerce ra TAddress = Some ea' ->
    elab_e D C (k_unck k) G e1 r1 mu1 ->
    coerce r1 (TUint 256) = Some e1' ->
    elab_s D C k G (SsLow kt ea (Some e1)) (low_stmt G kt ea' e1') (lt_env G kt)
| ES_Try : forall k G e0 f args rets body cerr cpanic call d e0' mu0 ps rs m args' mua
    body' G1 be Ge bp Gp ba Ga,
    elab_e D C (k_unck k) G e0 (RExp (TContract d) e0') mu0 ->
    find_x X d f = Some (ps, rs, m) ->
    ext_ok C d ps rs = true ->
    elab_as D C (k_unck k) G args ps args' mua ->
    try_rets_ok D rets rs = true ->
    elab_ss D C k (tenv_opt G (map fst rets) rs) body body' G1 ->
    elab_ss D C k (sebind G cerr) (spbody cerr) be Ge ->
    elab_ss D C k (spbind G cpanic) (spbody cpanic) bp Gp ->
    elab_ss D C k G (sopt_body call) ba Ga ->
    elab_s D C k G (SsTry e0 f None args rets body cerr cpanic call)
      (STry e0' f ps rs m None args' (map fst rets) body' (pput cerr be) (pput cpanic bp)
            (oput call ba)) G
| ES_TryV : forall k G e0 f e1 args rets body cerr cpanic call d e0' mu0 ps rs r1 mu1 e1' args'
    mua body' G1 be Ge bp Gp ba Ga,
    elab_e D C (k_unck k) G e0 (RExp (TContract d) e0') mu0 ->
    find_x X d f = Some (ps, rs, Payable) ->
    ext_ok C d ps rs = true ->
    elab_e D C (k_unck k) G e1 r1 mu1 ->
    coerce r1 (TUint 256) = Some e1' ->
    elab_as D C (k_unck k) G args ps args' mua ->
    try_rets_ok D rets rs = true ->
    elab_ss D C k (tenv_opt G (map fst rets) rs) body body' G1 ->
    elab_ss D C k (sebind G cerr) (spbody cerr) be Ge ->
    elab_ss D C k (spbind G cpanic) (spbody cpanic) bp Gp ->
    elab_ss D C k G (sopt_body call) ba Ga ->
    elab_s D C k G (SsTry e0 f (Some e1) args rets body cerr cpanic call)
      (STry e0' f ps rs Payable (Some e1') args' (map fst rets) body' (pput cerr be)
            (pput cpanic bp) (oput call ba)) G
(** Atribuição com desestruturação e [return] de tupla (F13b, ADR 0032). *)
| ES_AssignTupL : forall k G xs es tgts rs s',
    nodupb (somes xs) = true ->
    Forall2 (tgt_rel D C (k_unck k) G) xs tgts ->
    Forall2 (fun e r => exists mu, elab_e D C (k_unck k) G e r mu) es rs ->
    assign_list C tgts rs = Some s' ->
    elab_s D C k G (SsAssignTup xs (TuList es)) s' G
| ES_AssignTupC : forall k G xs e tgts s rts s',
    nodupb (somes xs) = true ->
    Forall2 (tgt_rel D C (k_unck k) G) xs tgts ->
    elab_tc D C (k_unck k) G e (tmp_binds 0 xs) s rts ->
    assign_call s tgts rts = Some s' ->
    elab_s D C k G (SsAssignTup xs (TuCall e)) s' G
| ES_ReturnTup : forall k G es rs s',
    Forall2 (fun e r => exists mu, elab_e D C (k_unck k) G e r mu) es rs ->
    return_list C (k_rets k) rs = Some s' ->
    elab_s D C k G (SsReturnTup es) s' G
| ES_ReturnCall : forall k G e s rts s',
    (2 <= List.length (k_rets k))%nat ->
    elab_tc D C (k_unck k) G e (ret_binds (k_rets k)) s rts ->
    return_call s (k_rets k) rts = Some s' ->
    elab_s D C k G (SsReturn (Some e)) s' G

with elab_ss (D : scontract) (C : contract) : kctx -> tenv -> list sstmt -> list stmt -> tenv -> Prop :=
| ESS_Nil : forall k G, elab_ss D C k G [] [] G
| ESS_Cons : forall k G s s' G1 ss ss' G2,
    elab_s D C k G s s' G1 ->
    elab_ss D C k G1 ss ss' G2 ->
    elab_ss D C k G (s :: ss) (s' :: ss') G2
| ESS_DeclTup : forall k G ds src ss1 G1 ss ss' G2,
    elab_dt D C (k_unck k) G ds src ss1 G1 ->
    elab_ss D C k G1 ss ss' G2 ->
    elab_ss D C k G (SsDeclTup ds src :: ss) (ss1 ++ ss') G2.

Scheme elab_s_mut := Induction for elab_s Sort Prop
with elab_ss_mut := Induction for elab_ss Sort Prop.
Combined Scheme elab_s_mutind from elab_s_mut, elab_ss_mut.

(** ** Declarações

    O cabeçalho de um contrato tem as variáveis (sem inicializadores) e as
    assinaturas das funções (com corpo vazio), com os tipos resolvidos: é o
    que a tipagem das expressões consulta. O contrato elaborado tem as mesmas
    assinaturas. *)

Definition is_immut (v : svar_decl) : bool :=
  match sv_kind v with VkImmut => true | _ => false end.

Definition hdr_var (c : scontract) (v : svar_decl) : option var_decl :=
  match resolve c (sv_type v) with
  | Some t => Some (mkVar (sv_name v) t (sv_vis v) None (is_immut v))
  | None => None
  end.

Definition hdr_fun (c : scontract) (f : sfun_decl) : option fun_decl :=
  match resolve_params c (sf_params f), resolve_params c (sf_rets f) with
  | Some ps, Some rs => Some (mkFun (sf_name f) ps rs (sf_vis f) (sf_mut f) [])
  | _, _ => None
  end.

(** Parâmetros de eventos e erros não indicam localização e são tratados
    como memória (seção "Tipos"): um tipo referência vira [TMem]. *)
Definition resolve_ev (c : scontract) (t : sty) : option ty :=
  match resolve c t with
  | Some t' => Some (if is_value_type t' then t' else TMem t')
  | None => None
  end.

Definition hdr_event (c : scontract) (d : sevent_decl) : option event_decl :=
  match map_opt (fun p => match resolve_ev c (fst p) with
                          | Some t => Some (t, snd p)
                          | None => None
                          end) (sev_params d) with
  | Some ps => Some (mkEvent (sev_name d) ps)
  | None => None
  end.

Definition hdr_error (c : scontract) (d : serror_decl) : option error_decl :=
  match map_opt (resolve_ev c) (ser_params d) with
  | Some ts => Some (mkError (ser_name d) ts)
  | None => None
  end.

Definition header (c : scontract) : option contract :=
  match map_opt (hdr_var c) (sc_vars c), map_opt (hdr_fun c) (sc_funs c),
        map_opt (hdr_event c) (sc_events c), map_opt (hdr_error c) (sc_errors c) with
  | Some vs, Some fs, Some evs, Some ers => Some (mkContract (sc_name c) vs fs None evs ers None None)
  | _, _, _, _ => None
  end.

(** Nomes de locais declarados num comando. *)
Fixpoint decl_names (s : sstmt) : list ident :=
  match s with
  | SsDecl _ x _ => [x]
  | SsBlock ss | SsUnchecked ss => flat_map decl_names ss
  | SsIf _ s1 s2 => decl_names s1 ++ decl_names s2
  | SsWhile _ s1 => decl_names s1
  | SsMod ps _ ss => map fst ps ++ flat_map decl_names ss
  | SsPlace ss => flat_map decl_names ss
  | SsLow (LtDecl x) _ _ => [x]
  | SsDeclTup ds _ => flat_map (fun o => match o with Some (x, _) => [x] | None => [] end) ds
  | SsTry _ _ _ _ rets body cerr cpanic call =>
      somes (map fst rets) ++ flat_map decl_names body
      ++ match cerr with
         | Some (Some x, b) => x :: flat_map decl_names b
         | Some (None, b) => flat_map decl_names b
         | None => []
         end
      ++ match cpanic with
         | Some (Some x, b) => x :: flat_map decl_names b
         | Some (None, b) => flat_map decl_names b
         | None => []
         end
      ++ match call with Some b => flat_map decl_names b | None => [] end
  | _ => []
  end.

(** Parâmetros e locais de um modificador. *)
Definition mod_locals (d : smod_decl) : list ident :=
  map fst (smd_params d) ++ flat_map decl_names (smd_body d).

Definition local_names (c : scontract) : list ident :=
  flat_map (fun f => map fst (sf_params f) ++ map fst (sf_rets f) ++ flat_map decl_names (sf_body f))
    (sc_funs c)
  ++ match sc_ctor c with
     | Some k => map fst (sk_params k) ++ flat_map decl_names (sk_body k)
     | None => []
     end
  ++ flat_map mod_locals (sc_mods c)
  ++ flat_map (fun f => flat_map decl_names (sf_body f))
       (match sc_receive c with Some f => [f] | None => [] end
        ++ match sc_fallback c with Some f => [f] | None => [] end).

(** Ocorrências do [_] num comando. *)
Fixpoint ph_count (s : sstmt) : nat :=
  match s with
  | SsPlaceholder => 1
  | SsBlock ss | SsUnchecked ss => list_sum (map ph_count ss)
  | SsIf _ s1 s2 => ph_count s1 + ph_count s2
  | SsWhile _ s1 => ph_count s1
  | _ => 0
  end.

Definition type_names (c : scontract) : list ident :=
  map st_name (sc_structs c) ++ map en_name (sc_enums c).

(** Declarações de tipos e modificadores: nomes distintos entre si e dos
    membros (F-Contrato, [type/modifier-function-same-name]), campos e
    membros de enum distintos, nenhuma local com o nome de um tipo ou de um
    modificador (R-SHADOW, [restrict/shadow-modifier]) e exatamente um [_]
    em cada modificador ([type/modifier-without-placeholder],
    R-PLACEHOLDER). *)
Definition tdecls_ok (c : scontract) : bool :=
  nodupb (type_names c ++ map sv_name (sc_vars c) ++ map sf_name (sc_funs c)
          ++ map sev_name (sc_events c) ++ map ser_name (sc_errors c)
          ++ map smd_name (sc_mods c))
  && forallb (fun d => nodupb (map fst (st_fields d))) (sc_structs c)
  && forallb (fun d => nodupb (en_members d)) (sc_enums c)
  && forallb (fun x => negb (existsb (String.eqb x) (type_names c ++ map smd_name (sc_mods c))))
       (local_names c)
  && forallb (fun d => Nat.eqb (list_sum (map ph_count (smd_body d))) 1) (sc_mods c).

(** Inicializadores são tipados com [Γ = ∅] fora de [unchecked] (F-Var). *)
Definition elab_var_rel (c : scontract) (H : contract) (v : svar_decl) (v' : var_decl)
    : Prop :=
  exists t, resolve c (sv_type v) = Some t /\
  match sv_init v with
  | None => v' = mkVar (sv_name v) t (sv_vis v) None (is_immut v)
  | Some e => exists e', elab_to_rel c H false SMap.empty e t e' /\
                         v' = mkVar (sv_name v) t (sv_vis v) (Some e') (is_immut v)
  end.

Definition elab_fun_rel (c : scontract) (H : contract) (f : sfun_decl) (f' : fun_decl)
    : Prop :=
  exists ps rs body G',
    resolve_params c (sf_params f) = Some ps /\
    resolve_params c (sf_rets f) = Some rs /\
    elab_ss c H (mkK rs false false false None) (tenv_of SMap.empty (ps ++ rs)) (sf_body f) body G' /\
    f' = mkFun (sf_name f) ps rs (sf_vis f) (sf_mut f) body.

Definition elab_ctor_rel (c : scontract) (H : contract) (k : sctor_decl) (k' : ctor_decl)
    : Prop :=
  exists ps body G',
    resolve_params c (sk_params k) = Some ps /\
    elab_ss c H (mkK [] false false true None) (tenv_of SMap.empty ps) (sk_body k) body G' /\
    k' = mkCtor ps body (sk_payable k).

(** Elaboração de um contrato já sem constantes (resultado de [prep]). *)
(** Uma declaração opcional e a sua elaboração. *)
Definition opt_rel {A B : Type} (R : A -> B -> Prop) (o : option A) (o' : option B) : Prop :=
  match o, o' with
  | None, None => True
  | Some a, Some b => R a b
  | _, _ => False
  end.

Definition elab_contract_rel0 (c : scontract) (c' : contract) : Prop :=
  tdecls_ok c = true /\
  exists H, header c = Some H /\
  c_name c' = sc_name c /\
  Forall2 (elab_var_rel c H) (sc_vars c) (c_vars c') /\
  Forall2 (elab_fun_rel c H) (sc_funs c) (c_funs c') /\
  c_events c' = c_events H /\
  c_errors c' = c_errors H /\
  match sc_ctor c, c_ctor c' with
  | None, None => True
  | Some k, Some k' => elab_ctor_rel c H k k'
  | _, _ => False
  end /\
  opt_rel (elab_fun_rel c H) (sc_receive c) (c_receive c') /\
  opt_rel (elab_fun_rel c H) (sc_fallback c) (c_fallback c').

(** ** Funções executáveis *)

Fixpoint elab_args (f : sexpr -> option (eres * mut)) (es : list sexpr) (ts : list ty)
    : option (list expr * mut) :=
  match es, ts with
  | [], [] => Some ([], MPure)
  | e :: es', t :: ts' =>
      match f e, elab_args f es' ts' with
      | Some (r, mu1), Some (es'', mu2) =>
          match coerce_pass r t with
          | Some e' => Some (e' :: es'', mut_join mu1 mu2)
          | None => None
          end
      | _, _ => None
      end
  | _, _ => None
  end.

Fixpoint elab_kargs (f : sexpr -> option (eres * mut)) (p : bool) (es : list sexpr)
    : option (list ty * list expr * mut) :=
  match es with
  | [] => Some ([], [], MPure)
  | e :: es' =>
      match f e, elab_kargs f p es' with
      | Some (r, mu1), Some (ts, es'', mu2) =>
          match karg p r with
          | Some (t, e') => Some (t :: ts, e' :: es'', mut_join mu1 mu2)
          | None => None
          end
      | _, _ => None
      end
  end.

(** Acesso ao campo [fl] de uma expressão de tipo [t] (struct). *)
Definition elab_field (D : scontract) (t : ty) (e1 : expr) (mu : mut) (fl : ident)
  : option (eres * mut) :=
  match struct_name t with
  | Some s =>
      match field_of D s fl with
      | Some i =>
          match field_ty t i with
          | Some ft => Some (RExp ft (EField e1 i), mut_join mu (loc_mut t))
          | None => None
          end
      | None => None
      end
  | None => None
  end.

Fixpoint elab_exp (D : scontract) (C : contract) (u : bool) (G : tenv) (e : sexpr) : option (eres * mut) :=
  match e with
  | SxBool b => Some (RExp TBool (ELit TBool (VBool b)), MPure)
  | SxNum z => if lit_ok z then Some (RLit z None, MPure) else None
  | SxHex z d => if hex_ok z d then Some (RLit z (Some d), MPure) else None
  | SxStr s => Some (RStr s, MPure)
  | SxName x =>
      match SMap.get G x with
      | Some t => Some (RExp t (EVar x), MPure)
      | None =>
          match find_var (c_vars C) x with
          | Some vd => Some (RExp (vd_type vd) (EState x), MView)
          | None => None
          end
      end
  | SxEnv a => Some (RExp (env_ty a) (EEnv a), MView)
  | SxUn op e1 =>
      match elab_exp D C u G e1 with
      | Some (r, mu) =>
          match elab_un u op r with Some r' => Some (r', mu) | None => None end
      | None => None
      end
  | SxBin op e1 e2 =>
      match elab_exp D C u G e1, elab_exp D C u G e2 with
      | Some (r1, mu1), Some (r2, mu2) =>
          match elab_bin u op r1 r2 with
          | Some r => if div_ok op e1 e2 r then Some (r, mut_join mu1 mu2) else None
          | None => None
          end
      | _, _ => None
      end
  | SxAnd e1 e2 =>
      match elab_exp D C u G e1, elab_exp D C u G e2 with
      | Some (r1, mu1), Some (r2, mu2) =>
          match coerce r1 TBool, coerce r2 TBool with
          | Some e1', Some e2' => Some (RExp TBool (EAnd e1' e2'), mut_join mu1 mu2)
          | _, _ => None
          end
      | _, _ => None
      end
  | SxOr e1 e2 =>
      match elab_exp D C u G e1, elab_exp D C u G e2 with
      | Some (r1, mu1), Some (r2, mu2) =>
          match coerce r1 TBool, coerce r2 TBool with
          | Some e1', Some e2' => Some (RExp TBool (EOr e1' e2'), mut_join mu1 mu2)
          | _, _ => None
          end
      | _, _ => None
      end
  | SxCond e0 e1 e2 =>
      match elab_exp D C u G e0, elab_exp D C u G e1, elab_exp D C u G e2 with
      | Some (r0, mu0), Some (r1, mu1), Some (r2, mu2) =>
          match elab_cond r0 r1 r2 with
          | Some r => Some (r, mut_join (mut_join mu0 mu1) mu2)
          | None => None
          end
      | _, _, _ => None
      end
  | SxIndex e1 e2 =>
      match elab_exp D C u G e1, elab_exp D C u G e2 with
      | Some (r1, mu1), Some (r2, mu2) => elab_index r1 r2 (mut_join mu1 mu2)
      | _, _ => None
      end
  | SxConv st e1 =>
      match resolve D st, elab_exp D C u G e1 with
      | Some t, Some (r, mu) =>
          match elab_conv t r with Some r' => Some (r', mu) | None => None end
      | _, _ => None
      end
  | SxMin st =>
      match resolve D st with
      | Some t => match elab_min t with Some r => Some (r, MPure) | None => None end
      | None => None
      end
  | SxMax st =>
      match resolve D st with
      | Some t => match elab_max t with Some r => Some (r, MPure) | None => None end
      | None => None
      end
  | SxField e1 fl =>
      match elab_exp D C u G e1 with
      | Some (RExp t e1', mu) =>
          match struct_name t with
          | Some s =>
              match field_of D s fl with
              | Some i =>
                  match field_ty t i with
                  | Some ft => Some (RExp ft (EField e1' i), mut_join mu (loc_mut t))
                  | None => None
                  end
              | None => None
              end
          | None => None
          end
      | _ => None
      end
  | SxEnumVal en v => match elab_enum D en v with Some r => Some (r, MPure) | None => None end
  | SxLength e1 =>
      match elab_exp D C u G e1 with
      | Some (RExp t e1', mu) =>
          match elem_ty t with
          | Some _ => Some (RExp (TUint 256) (ELength e1'), mut_join mu (loc_mut t))
          | None =>
              match elab_field D t e1' mu "length"%string with
              | Some r => Some r
              | None =>
                  match t with
                  | TBytes m =>
                      if valid_bytes m then Some (RExp (TUint 8) (bytes_len u m e1'), mu) else None
                  | _ => None
                  end
              end
          end
      | _ => None
      end
  | SxCall f args =>
      match find_fun (c_funs C) f with
      | Some fd =>
          if ext_only (fd_vis fd) then None
          else
            match fd_rets fd with
            | [(_, t)] =>
                match elab_args (elab_exp D C u G) args (map snd (fd_params fd)) with
                | Some (args', mu) => Some (RExp t (ECall f args'), mut_join mu (mut_of (fd_mut fd)))
                | None => None
                end
            | _ => None
            end
      | None =>
          match resolve D (SyNamed f) with
          | Some (TStruct s fs) =>
              if String.eqb s f && mem_ok (TStruct s fs) then
                match elab_args (elab_exp D C u G) args (map mem_of fs) with
                | Some (args', mu) =>
                    Some (RExp (TMem (TStruct s fs)) (EStruct (TStruct s fs) args'), mu)
                | None => None
                end
              else None
          | _ => None
          end
      end
  | SxNew st e1 =>
      match resolve D st, elab_exp D C u G e1 with
      | Some et, Some (r, mu) =>
          if mem_ok (TDArray et) then
            match coerce r (TUint 256) with
            | Some e' => Some (RExp (TMem (TDArray et)) (ENew et e'), mu)
            | None => None
            end
          else None
      | _, _ => None
      end
  | SxPayable e1 =>
      match elab_exp D C u G e1 with
      | Some (r, mu) => match elab_payable r with Some r' => Some (r', mu) | None => None end
      | None => None
      end
  | SxBalance e1 =>
      match elab_exp D C u G e1 with
      | Some (r, mu) =>
          match coerce r TAddress with
          | Some e' => Some (RExp (TUint 256) (EBalance e'), mut_join mu MView)
          | None =>
              match r with
              | RExp t e1' => elab_field D t e1' mu "balance"%string
              | RLit _ _ | RStr _ => None
              end
          end
      | None => None
      end
  | SxConst _ st e1 =>
      match resolve D st, elab_exp D C u G e1 with
      | Some t, Some (r, mu) =>
          match coerce r t with Some e' => Some (RExp t e', mu) | None => None end
      | _, _ => None
      end
  | SxThis =>
      Some (RExp (TContract (c_name C)) (EConv TAddress (TContract (c_name C)) (EEnv EvThis)),
            MView)
  | SxExt e0 f ev args =>
      match elab_exp D C u G e0 with
      | Some (RExp (TContract d) e0', mu0) =>
          match find_x X d f with
          | Some (ps, rs, m) =>
              if ext_ok C d ps rs then
                match elab_args (elab_exp D C u G) args ps,
                      match ev with
                      | None => Some (None, MPure)
                      | Some e1 =>
                          if is_payable m then
                            match elab_exp D C u G e1 with
                            | Some (r1, mu1) =>
                                match coerce r1 (TUint 256) with
                                | Some e1' => Some (Some e1', mu1)
                                | None => None
                                end
                            | None => None
                            end
                          else None
                      end, rs with
                | Some (args', mua), Some (ev', muv), [t] =>
                    Some (RExp t (EExt e0' f ps rs m ev' args'),
                          mut_join (mut_join mu0 (mut_join muv mua)) (mut_of m))
                | _, _, _ => None
                end
              else None
          | None => None
          end
      | _ => None
      end
  | SxKeccak p args =>
      match elab_kargs (elab_exp D C u G) p args with
      | Some (ts, args', mu) => Some (RExp (TBytes 32) (EKeccak p ts args'), mu)
      | None => None
      end
  end.

Definition elab_to (D : scontract) (C : contract) (u : bool) (G : tenv) (e : sexpr) (t : ty) : option expr :=
  match elab_exp D C u G e with Some (r, _) => coerce_pass r t | None => None end.

Definition elab_store (D : scontract) (C : contract) (u : bool) (G : tenv) (e : sexpr) (t : ty) : option expr :=
  match elab_exp D C u G e with Some (r, _) => coerce_store r t | None => None end.

Definition elab_assign (D : scontract) (C : contract) (u : bool) (G : tenv) (lv e : sexpr) : option stmt :=
  match elab_exp D C u G lv with
  | Some (RExp t lv', _) =>
      match elab_store D C u G e t with Some e' => Some (SAssign lv' e') | None => None end
  | _ => None
  end.

(** [lv op= e] só se aplica a tipos valor: [coerce]. A operação elaborada é
    sempre um [EBin] com [lv] à esquerda (ADR 0027). *)
Definition elab_opassign (D : scontract) (C : contract) (u : bool) (G : tenv) (op : binop) (lv e : sexpr) : option stmt :=
  match elab_exp D C u G lv with
  | Some (RExp t lv', _) =>
      match elab_to D C u G (SxBin op lv e) t with
      | Some (EBin op' t' m l e2) => Some (SOpAssign op' t' m l e2)
      | _ => None
      end
  | _ => None
  end.

Definition elab_msg (D : scontract) (C : contract) (u : bool) (G : tenv) (m : option sexpr)
    : option (option expr) :=
  match m with
  | None => Some None
  | Some e => match elab_to D C u G e TString with Some e' => Some (Some e') | None => None end
  end.

(** [dt] elabora as declarações com desestruturação, que viram vários
    comandos (F13b). *)
Fixpoint elab_seq (es : kctx -> tenv -> sstmt -> option (stmt * tenv))
    (dt : kctx -> tenv -> sstmt -> option (list stmt * tenv)) (k : kctx)
    (G : tenv) (ss : list sstmt) : option (list stmt * tenv) :=
  match ss with
  | [] => Some ([], G)
  | s :: ss' =>
      match es k G s with
      | Some (s', G1) =>
          match elab_seq es dt k G1 ss' with
          | Some (ss'', G2) => Some (s' :: ss'', G2)
          | None => None
          end
      | None =>
          match dt k G s with
          | Some (ss1, G1) =>
              match elab_seq es dt k G1 ss' with
              | Some (ss'', G2) => Some (ss1 ++ ss'', G2)
              | None => None
              end
          | None => None
          end
      end
  end.

(** Chamada externa como comando ([SsExt]); também a leitura de
    [c.push(...)] e [c.pop()] com [c] de tipo contrato (ADR 0022). *)
Definition elab_ext_s (D : scontract) (C : contract) (u : bool) (G : tenv) (e0 : sexpr)
  (f : ident) (ev : option sexpr) (args : list sexpr) : option (stmt * tenv) :=
  match elab_exp D C u G e0 with
  | Some (RExp (TContract d) e0', _) =>
      match find_x X d f with
      | Some (ps, rs, m) =>
          if ext_ok C d ps rs then
            match elab_args (elab_exp D C u G) args ps, ev with
            | Some (args', _), None => Some (SExt e0' f ps rs m None args' [], G)
            | Some (args', _), Some e1 =>
                if is_payable m then
                  match elab_exp D C u G e1 with
                  | Some (r1, _) =>
                      match coerce r1 (TUint 256) with
                      | Some e1' => Some (SExt e0' f ps rs m (Some e1') args' [], G)
                      | None => None
                      end
                  | None => None
                  end
                else None
            | None, _ => None
            end
          else None
      | None => None
      end
  | _ => None
  end.

(** Tuplas (F13b): os componentes, os alvos e a chamada com vários retornos. *)
Definition elab_list (D : scontract) (C : contract) (u : bool) (G : tenv) (es : list sexpr)
    : option (list eres) :=
  map_opt (fun e => match elab_exp D C u G e with Some (r, _) => Some r | None => None end) es.

Definition elab_tgt (D : scontract) (C : contract) (u : bool) (G : tenv) (o : option ident)
    : option (option (expr * ty)) :=
  match o with
  | None => Some None
  | Some x =>
      match elab_exp D C u G (SxName x) with
      | Some (RExp t lv, _) => Some (Some (lv, t))
      | _ => None
      end
  end.

Definition elab_tcall (D : scontract) (C : contract) (u : bool) (G : tenv) (e : sexpr)
    (xs : list (option ident)) : option (stmt * list ty) :=
  match e with
  | SxCall f args =>
      match find_fun (c_funs C) f with
      | Some fd =>
          match elab_args (elab_exp D C u G) args (map snd (fd_params fd)) with
          | Some (args', _) => Some (SCall f args' xs, map snd (fd_rets fd))
          | None => None
          end
      | None => None
      end
  | SxExt e0 f ev args =>
      match elab_exp D C u G e0 with
      | Some (RExp (TContract d) e0', _) =>
          match find_x X d f with
          | Some (ps, rs, m) =>
              if ext_ok C d ps rs then
                match elab_args (elab_exp D C u G) args ps, ev with
                | Some (args', _), None => Some (SExt e0' f ps rs m None args' xs, rs)
                | Some (args', _), Some e1 =>
                    if is_payable m then
                      match elab_exp D C u G e1 with
                      | Some (r1, _) =>
                          match coerce r1 (TUint 256) with
                          | Some e1' => Some (SExt e0' f ps rs m (Some e1') args' xs, rs)
                          | None => None
                          end
                      | None => None
                      end
                    else None
                | None, _ => None
                end
              else None
          | None => None
          end
      | _ => None
      end
  | _ => None
  end.

Definition elab_decltup (D : scontract) (C : contract) (k : kctx) (G : tenv) (s : sstmt)
    : option (list stmt * tenv) :=
  let u := k_unck k in
  match s with
  | SsDeclTup ds src =>
      match resolve_ds D ds with
      | Some ds' =>
          match src with
          | TuList es =>
              match elab_list D C u G es with
              | Some rs =>
                  match decl_list C ds' rs with
                  | Some ss => Some (ss, decl_env G ds')
                  | None => None
                  end
              | None => None
              end
          | TuCall e =>
              match elab_tcall D C u G e (dbinds ds') with
              | Some (s1, rts) =>
                  match call_decls ds' rts with
                  | Some ss => Some (s1 :: ss, decl_env G ds')
                  | None => None
                  end
              | None => None
              end
          end
      | None => None
      end
  | _ => None
  end.

Fixpoint elab_stmt (D : scontract) (C : contract) (k : kctx) (G : tenv) (s : sstmt) : option (stmt * tenv) :=
  let u := k_unck k in
  match s with
  | SsDecl st x None =>
      match resolve_l D st with Some t => Some (SDecl t x None, SMap.set G x t) | None => None end
  | SsDecl st x (Some e) =>
      match resolve_l D st with
      | Some t =>
          match elab_to D C u G e t with
          | Some e' => Some (SDecl t x (Some e'), SMap.set G x t)
          | None => None
          end
      | None => None
      end
  | SsAssign lv e =>
      match elab_assign D C u G lv e with Some s' => Some (s', G) | None => None end
  | SsOpAssign op lv e =>
      match elab_opassign D C u G op lv e with Some s' => Some (s', G) | None => None end
  | SsCall f args =>
      match find_fun (c_funs C) f with
      | Some fd =>
          match elab_args (elab_exp D C u G) args (map snd (fd_params fd)) with
          | Some (args', _) => Some (SCall f args' [], G)
          | None => None
          end
      | None => None
      end
  | SsBlock ss =>
      match elab_seq (elab_stmt D C) (elab_decltup D C) k G ss with
      | Some (ss', _) => Some (SBlock ss', G)
      | None => None
      end
  | SsUnchecked ss =>
      match elab_seq (elab_stmt D C) (elab_decltup D C) (set_unck k) G ss with
      | Some (ss', _) => Some (SUnchecked ss', G)
      | None => None
      end
  | SsIf e s1 s2 =>
      match elab_to D C u G e TBool, elab_stmt D C k G s1, elab_stmt D C k G s2 with
      | Some e', Some (s1', _), Some (s2', _) => Some (SIf e' s1' s2', G)
      | _, _, _ => None
      end
  | SsWhile e s1 =>
      match elab_to D C u G e TBool, elab_stmt D C (set_loop k) G s1 with
      | Some e', Some (s1', _) => Some (SWhile e' s1', G)
      | _, _ => None
      end
  | SsBreak => Some (SBreak, G)
  | SsContinue => Some (SContinue, G)
  | SsReturn None => match k_rets k with [] => Some (SReturn None, G) | _ => None end
  | SsReturn (Some e) =>
      match k_rets k with
      | [(_, t)] =>
          match elab_to D C u G e t with
          | Some e' => Some (SReturn (Some e'), G)
          | None => None
          end
      | rets =>
          if Nat.leb 2 (List.length rets) then
            match elab_tcall D C u G e (ret_binds rets) with
            | Some (s1, rts) =>
                match return_call s1 rets rts with Some s' => Some (s', G) | None => None end
            | None => None
            end
          else None
      end
  | SsRequire e m =>
      match elab_to D C u G e TBool, elab_msg D C u G m with
      | Some e', Some m' => Some (SRequire e' m', G)
      | _, _ => None
      end
  | SsRevert m =>
      match elab_msg D C u G m with Some m' => Some (SRevert m', G) | None => None end
  | SsAssert e =>
      match elab_to D C u G e TBool with Some e' => Some (SAssert e', G) | None => None end
  | SsDelete lv =>
      match elab_exp D C u G lv with
      | Some (RExp _ lv', _) => Some (SDelete lv', G)
      | _ => None
      end
  | SsPush lv None =>
      match elab_exp D C u G lv with
      | Some (RExp t lv', _) =>
          if is_cty t then elab_ext_s D C u G lv "push"%string None []
          else Some (SPush lv' None, G)
      | _ => None
      end
  | SsPush lv (Some e) =>
      match elab_exp D C u G lv with
      | Some (RExp t lv', _) =>
          match elem_ty t with
          | Some et =>
              match elab_store D C u G e et with
              | Some e' => Some (SPush lv' (Some e'), G)
              | None => None
              end
          | None => if is_cty t then elab_ext_s D C u G lv "push"%string None [e] else None
          end
      | _ => None
      end
  | SsPop lv =>
      match elab_exp D C u G lv with
      | Some (RExp t lv', _) =>
          if is_cty t then elab_ext_s D C u G lv "pop"%string None []
          else Some (SPop lv', G)
      | _ => None
      end
  | SsEmit ev args =>
      match find_event (c_events C) ev with
      | Some ed =>
          match elab_args (elab_exp D C u G) args (map fst (ev_params ed)) with
          | Some (args', _) => Some (SEmit ev args', G)
          | None => None
          end
      | None => None
      end
  | SsRevertErr er args =>
      match find_error (c_errors C) er with
      | Some ed =>
          match elab_args (elab_exp D C u G) args (er_params ed) with
          | Some (args', _) => Some (SRevertErr er args', G)
          | None => None
          end
      | None => None
      end
  | SsRequireErr e er args =>
      match elab_to D C u G e TBool, find_error (c_errors C) er with
      | Some e', Some ed =>
          match elab_args (elab_exp D C u G) args (er_params ed) with
          | Some (args', _) => Some (SRequireErr e' er args', G)
          | None => None
          end
      | _, _ => None
      end
  | SsPlaceholder => None
  | SsMod sps args body =>
      match resolve_params D sps with
      | Some ps =>
          match elab_args (elab_exp D C u G) args (map snd ps),
                elab_seq (elab_stmt D C) (elab_decltup D C) (kmod k) (tenv_of G ps) body with
          | Some (args', _), Some (body', _) => Some (SMod ps args' body', G)
          | _, _ => None
          end
      | None => None
      end
  | SsPlace ss =>
      match k_mod k with
      | Some (rs, c) =>
          match elab_seq (elab_stmt D C) (elab_decltup D C) (kplace rs c) G ss with
          | Some (ss', _) => Some (SPlace ss', G)
          | None => None
          end
      | None => None
      end
  | SsExt e0 f ev args => elab_ext_s D C u G e0 f ev args
  | SsLow kt ea ev =>
      match elab_exp D C u G ea with
      | Some (ra, _) =>
          match coerce ra TAddress with
          | Some ea' =>
              match ev with
              | None => Some (low_stmt G kt ea' (ELit (TUint 256) (VInt 0)), lt_env G kt)
              | Some e1 =>
                  match elab_exp D C u G e1 with
                  | Some (r1, _) =>
                      match coerce r1 (TUint 256) with
                      | Some e1' => Some (low_stmt G kt ea' e1', lt_env G kt)
                      | None => None
                      end
                  | None => None
                  end
              end
          | None => None
          end
      | None => None
      end
  | SsTry e0 f ev args rets body cerr cpanic call =>
      match elab_exp D C u G e0 with
      | Some (RExp (TContract d) e0', _) =>
          match find_x X d f with
          | Some (ps, rs, m) =>
              if ext_ok C d ps rs && try_rets_ok D rets rs then
                match elab_args (elab_exp D C u G) args ps,
                      match ev with
                      | None => Some None
                      | Some e1 =>
                          if is_payable m then
                            match elab_exp D C u G e1 with
                            | Some (r1, _) =>
                                match coerce r1 (TUint 256) with
                                | Some e1' => Some (Some e1')
                                | None => None
                                end
                            | None => None
                            end
                          else None
                      end,
                      elab_seq (elab_stmt D C) (elab_decltup D C) k (tenv_opt G (map fst rets) rs) body,
                      match cerr with
                      | Some (_, b) => elab_seq (elab_stmt D C) (elab_decltup D C) k (sebind G cerr) b
                      | None => Some ([], G)
                      end,
                      match cpanic with
                      | Some (_, b) => elab_seq (elab_stmt D C) (elab_decltup D C) k (spbind G cpanic) b
                      | None => Some ([], G)
                      end,
                      match call with
                      | Some b => elab_seq (elab_stmt D C) (elab_decltup D C) k G b
                      | None => Some ([], G)
                      end with
                | Some (args', _), Some ev', Some (body', _), Some (be, _), Some (bp, _),
                  Some (ba, _) =>
                    Some (STry e0' f ps rs m ev' args' (map fst rets) body' (pput cerr be)
                            (pput cpanic bp) (oput call ba), G)
                | _, _, _, _, _, _ => None
                end
              else None
          | None => None
          end
      | _ => None
      end
  | SsDeclTup _ _ => None
  | SsAssignTup xs src =>
      if nodupb (somes xs) then
        match map_opt (elab_tgt D C u G) xs with
        | Some tgts =>
            match src with
            | TuList es =>
                match elab_list D C u G es with
                | Some rs => match assign_list C tgts rs with Some s' => Some (s', G) | None => None end
                | None => None
                end
            | TuCall e =>
                match elab_tcall D C u G e (tmp_binds 0 xs) with
                | Some (s1, rts) =>
                    match assign_call s1 tgts rts with Some s' => Some (s', G) | None => None end
                | None => None
                end
            end
        | None => None
        end
      else None
  | SsReturnTup es =>
      match elab_list D C u G es with
      | Some rs => match return_list C (k_rets k) rs with Some s' => Some (s', G) | None => None end
      | None => None
      end
  end.

Definition elab_var (c : scontract) (H : contract) (v : svar_decl) : option var_decl :=
  match resolve c (sv_type v) with
  | Some t =>
      match sv_init v with
      | None => Some (mkVar (sv_name v) t (sv_vis v) None (is_immut v))
      | Some e =>
          match elab_to c H false SMap.empty e t with
          | Some e' => Some (mkVar (sv_name v) t (sv_vis v) (Some e') (is_immut v))
          | None => None
          end
      end
  | None => None
  end.

Definition elab_fun (c : scontract) (H : contract) (f : sfun_decl) : option fun_decl :=
  match resolve_params c (sf_params f), resolve_params c (sf_rets f) with
  | Some ps, Some rs =>
      match elab_seq (elab_stmt c H) (elab_decltup c H) (mkK rs false false false None) (tenv_of SMap.empty (ps ++ rs))
              (sf_body f) with
      | Some (body, _) => Some (mkFun (sf_name f) ps rs (sf_vis f) (sf_mut f) body)
      | None => None
      end
  | _, _ => None
  end.

Definition elab_ctor (c : scontract) (H : contract) (k : sctor_decl) : option ctor_decl :=
  match resolve_params c (sk_params k) with
  | Some ps =>
      match elab_seq (elab_stmt c H) (elab_decltup c H) (mkK [] false false true None) (tenv_of SMap.empty ps) (sk_body k) with
      | Some (body, _) => Some (mkCtor ps body (sk_payable k))
      | None => None
      end
  | None => None
  end.

(** Elabora uma declaração opcional: [Some None] se não há declaração. *)
Definition opt_map {A B : Type} (f : A -> option B) (o : option A) : option (option B) :=
  match o with
  | None => Some None
  | Some a => match f a with Some b => Some (Some b) | None => None end
  end.

Lemma opt_map_correct : forall {A B} (f : A -> option B) (R : A -> B -> Prop),
  (forall a b, f a = Some b <-> R a b) ->
  forall o o', opt_map f o = Some o' <-> opt_rel R o o'.
Proof.
  intros A B f R Hf [a|] [b|]; simpl; split; intro H; try discriminate; try contradiction; auto.
  - destruct (f a) eqn:E; [|discriminate]. injection H as <-. now apply Hf.
  - apply Hf in H. now rewrite H.
  - destruct (f a); discriminate.
Qed.

Definition elab_contract0 (c : scontract) : option contract :=
  if tdecls_ok c then
    match header c with
    | Some H =>
        match map_opt (elab_var c H) (sc_vars c), map_opt (elab_fun c H) (sc_funs c),
              match sc_ctor c with
              | None => Some None
              | Some k => match elab_ctor c H k with Some k' => Some (Some k') | None => None end
              end,
              opt_map (elab_fun c H) (sc_receive c), opt_map (elab_fun c H) (sc_fallback c) with
        | Some vs, Some fs, Some k, Some rv, Some fb =>
            Some (mkContract (sc_name c) vs fs k (c_events H) (c_errors H) rv fb)
        | _, _, _, _, _ => None
        end
    | None => None
    end
  else None.

(** ** Constantes (ADR 0015)

    Uma constante denota a sua expressão, avaliada no contexto de cada uso:
    num bloco [unchecked], as operações dela também truncam
    [Constants: test_constantInUnchecked], e as operações têm os tipos da
    expressão, antes da conversão para o tipo declarado
    [Constants: test_constantNarrowOperands]. Uma constante cujo valor
    transborda não impede a implantação; ler a constante reverte
    [Constants: test_constantOverflowAtUse]. Uma constante pode usar outra
    declarada depois [Constants: test_constantDeclaredLater].

    Antes de elaborar o contrato, [prep] substitui cada nome de constante por
    [SxConst], com as constantes da expressão também substituídas; tira as
    constantes das variáveis; e, para cada constante pública, acrescenta o
    getter como uma função [external pure] [Constants: test_constantGetter].
    Uma dependência cíclica esgota o fuel ([type/constant-cycle]). *)

Definition is_const (v : svar_decl) : bool :=
  match sv_kind v with VkConst => true | _ => false end.

Definition cdef (v : svar_decl) : list (ident * (sty * sexpr)) :=
  match sv_kind v, sv_init v with
  | VkConst, Some e => [(sv_name v, (sv_type v, e))]
  | _, _ => []
  end.

Definition cdefs (c : scontract) : list (ident * (sty * sexpr)) := flat_map cdef (sc_vars c).

Fixpoint lookup_def (x : ident) (ds : list (ident * (sty * sexpr))) : option (sty * sexpr) :=
  match ds with
  | [] => None
  | (y, d) :: ds' => if String.eqb x y then Some d else lookup_def x ds'
  end.

(** O fuel é consumido a cada constante substituída: sem ciclos, a
    profundidade não passa do número de constantes. *)
Fixpoint inline_e (fuel : nat) (ds : list (ident * (sty * sexpr))) (e : sexpr) {struct fuel}
    : option sexpr :=
  let fix go (e : sexpr) : option sexpr :=
    match e with
    | SxName x =>
        match lookup_def x ds with
        | Some (t, ex) =>
            match fuel with
            | O => None
            | S f => let* ex' := inline_e f ds ex in Some (SxConst x t ex')
            end
        | None => Some e
        end
    | SxBool _ | SxNum _ | SxHex _ _ | SxEnv _ | SxMin _ | SxMax _ | SxEnumVal _ _
    | SxStr _ => Some e
    | SxUn op e1 => let* e1' := go e1 in Some (SxUn op e1')
    | SxBin op e1 e2 => let* e1' := go e1 in let* e2' := go e2 in Some (SxBin op e1' e2')
    | SxAnd e1 e2 => let* e1' := go e1 in let* e2' := go e2 in Some (SxAnd e1' e2')
    | SxOr e1 e2 => let* e1' := go e1 in let* e2' := go e2 in Some (SxOr e1' e2')
    | SxCond e0 e1 e2 =>
        let* e0' := go e0 in let* e1' := go e1 in let* e2' := go e2 in Some (SxCond e0' e1' e2')
    | SxIndex e1 e2 => let* e1' := go e1 in let* e2' := go e2 in Some (SxIndex e1' e2')
    | SxConv t e1 => let* e1' := go e1 in Some (SxConv t e1')
    | SxField e1 fl => let* e1' := go e1 in Some (SxField e1' fl)
    | SxLength e1 => let* e1' := go e1 in Some (SxLength e1')
    | SxCall f args => let* args' := map_opt go args in Some (SxCall f args')
    | SxNew t e1 => let* e1' := go e1 in Some (SxNew t e1')
    | SxConst x t e1 => let* e1' := go e1 in Some (SxConst x t e1')
    | SxPayable e1 => let* e1' := go e1 in Some (SxPayable e1')
    | SxBalance e1 => let* e1' := go e1 in Some (SxBalance e1')
    | SxThis => Some e
    | SxExt e0 f ev args =>
        let* e0' := go e0 in
        let* ev' := match ev with
                    | None => Some None
                    | Some e1 => let* e1' := go e1 in Some (Some e1')
                    end in
        let* args' := map_opt go args in Some (SxExt e0' f ev' args')
    | SxKeccak p args => let* args' := map_opt go args in Some (SxKeccak p args')
    end
  in go e.

Definition inline_o (n : nat) (ds : list (ident * (sty * sexpr))) (o : option sexpr)
    : option (option sexpr) :=
  match o with
  | None => Some None
  | Some e => let* e' := inline_e n ds e in Some (Some e')
  end.

Definition inline_t (n : nat) (ds : list (ident * (sty * sexpr))) (src : stup) : option stup :=
  match src with
  | TuCall e => let* e' := inline_e n ds e in Some (TuCall e')
  | TuList es => let* es' := map_opt (inline_e n ds) es in Some (TuList es')
  end.

Fixpoint inline_s (n : nat) (ds : list (ident * (sty * sexpr))) (s : sstmt) : option sstmt :=
  let ie := inline_e n ds in
  match s with
  | SsDecl t x init => let* i := inline_o n ds init in Some (SsDecl t x i)
  | SsAssign lv e => let* lv' := ie lv in let* e' := ie e in Some (SsAssign lv' e')
  | SsOpAssign op lv e => let* lv' := ie lv in let* e' := ie e in Some (SsOpAssign op lv' e')
  | SsCall f args => let* a := map_opt ie args in Some (SsCall f a)
  | SsBlock ss => let* ss' := map_opt (inline_s n ds) ss in Some (SsBlock ss')
  | SsUnchecked ss => let* ss' := map_opt (inline_s n ds) ss in Some (SsUnchecked ss')
  | SsIf e s1 s2 =>
      let* e' := ie e in let* s1' := inline_s n ds s1 in let* s2' := inline_s n ds s2 in
      Some (SsIf e' s1' s2')
  | SsWhile e s1 => let* e' := ie e in let* s1' := inline_s n ds s1 in Some (SsWhile e' s1')
  | SsBreak | SsContinue => Some s
  | SsRevert m => let* m' := inline_o n ds m in Some (SsRevert m')
  | SsReturn o => let* o' := inline_o n ds o in Some (SsReturn o')
  | SsRequire e m => let* e' := ie e in let* m' := inline_o n ds m in Some (SsRequire e' m')
  | SsAssert e => let* e' := ie e in Some (SsAssert e')
  | SsDelete lv => let* lv' := ie lv in Some (SsDelete lv')
  | SsPush lv o => let* lv' := ie lv in let* o' := inline_o n ds o in Some (SsPush lv' o')
  | SsPop lv => let* lv' := ie lv in Some (SsPop lv')
  | SsEmit ev args => let* a := map_opt ie args in Some (SsEmit ev a)
  | SsRevertErr er args => let* a := map_opt ie args in Some (SsRevertErr er a)
  | SsRequireErr e er args =>
      let* e' := ie e in let* a := map_opt ie args in Some (SsRequireErr e' er a)
  | SsPlaceholder => Some s
  | SsMod ps args body =>
      let* a := map_opt ie args in let* b := map_opt (inline_s n ds) body in Some (SsMod ps a b)
  | SsPlace ss => let* ss' := map_opt (inline_s n ds) ss in Some (SsPlace ss')
  | SsExt e0 f ev args =>
      let* e0' := ie e0 in let* ev' := inline_o n ds ev in let* a := map_opt ie args in
      Some (SsExt e0' f ev' a)
  | SsLow kt ea ev =>
      let* ea' := ie ea in let* ev' := inline_o n ds ev in Some (SsLow kt ea' ev')
  | SsTry e0 f ev args rets body cerr cpanic call =>
      let* e0' := ie e0 in let* ev' := inline_o n ds ev in let* a := map_opt ie args in
      let* b := map_opt (inline_s n ds) body in
      let* ce := match cerr with
                 | Some (x, bb) => let* bb' := map_opt (inline_s n ds) bb in Some (Some (x, bb'))
                 | None => Some None
                 end in
      let* cp := match cpanic with
                 | Some (x, bb) => let* bb' := map_opt (inline_s n ds) bb in Some (Some (x, bb'))
                 | None => Some None
                 end in
      let* ca := match call with
                 | Some bb => let* bb' := map_opt (inline_s n ds) bb in Some (Some bb')
                 | None => Some None
                 end in
      Some (SsTry e0' f ev' a rets b ce cp ca)
  | SsDeclTup dts src => let* src' := inline_t n ds src in Some (SsDeclTup dts src')
  | SsAssignTup xs src => let* src' := inline_t n ds src in Some (SsAssignTup xs src')
  | SsReturnTup es => let* es' := map_opt ie es in Some (SsReturnTup es')
  end.

Definition inline_f (n : nat) (ds : list (ident * (sty * sexpr))) (f : sfun_decl)
    : option sfun_decl :=
  let* b := map_opt (inline_s n ds) (sf_body f) in
  Some (mkSFun (sf_name f) (sf_params f) (sf_rets f) (sf_vis f) (sf_mut f) b (sf_mods f)).

Definition const_getter (v : svar_decl) : list sfun_decl :=
  match sv_kind v, sv_vis v with
  | VkConst, Public =>
      [mkSFun (sv_name v) []
              [(""%string, match sv_type v with SyString => SyMem SyString | t => t end)]
              External Pure [SsReturn (Some (SxName (sv_name v)))] []]
  | _, _ => []
  end.



(** ** Modificadores (ADR 0016)

    A elaboração expande a cadeia de modificadores de cada função e do
    construtor: a aplicação [m(a⃗)] vira [SsMod q⃗ a⃗ B], em que [B] é o corpo
    de [m] com o [_] substituído por [SsPlace] com o restante da cadeia e,
    no fim, o corpo da função. Os parâmetros e as locais de cada instância
    recebem nomes únicos, [m#i.x], que não colidem com nomes do programa (um
    identificador não contém [#]); os argumentos não são renomeados, porque
    pertencem ao ponto de aplicação. Assim cada modificador vê só os seus
    nomes, como na especificação.

    Cada modificador também é conferido uma vez, isoladamente e com os
    nomes originais, mesmo que não seja usado: [prep] acrescenta a função
    privada [#m], nunca chamada, que aplica [m] aos seus parâmetros com o
    [_] vazio. A tipagem dela verifica o corpo de [m] (F-Mod), inclusive
    R-SHADOW para os nomes dele. *)

Fixpoint rn_e (r : ident -> ident) (e : sexpr) : sexpr :=
  match e with
  | SxName x => SxName (r x)
  | SxBool _ | SxNum _ | SxHex _ _ | SxEnv _ | SxMin _ | SxMax _ | SxEnumVal _ _
  | SxStr _ => e
  | SxUn op e1 => SxUn op (rn_e r e1)
  | SxBin op e1 e2 => SxBin op (rn_e r e1) (rn_e r e2)
  | SxAnd e1 e2 => SxAnd (rn_e r e1) (rn_e r e2)
  | SxOr e1 e2 => SxOr (rn_e r e1) (rn_e r e2)
  | SxCond e0 e1 e2 => SxCond (rn_e r e0) (rn_e r e1) (rn_e r e2)
  | SxIndex e1 e2 => SxIndex (rn_e r e1) (rn_e r e2)
  | SxConv t e1 => SxConv t (rn_e r e1)
  | SxField e1 fl => SxField (rn_e r e1) fl
  | SxLength e1 => SxLength (rn_e r e1)
  | SxCall f args => SxCall f (map (rn_e r) args)
  | SxNew t e1 => SxNew t (rn_e r e1)
  | SxConst x t e1 => SxConst x t (rn_e r e1)
  | SxPayable e1 => SxPayable (rn_e r e1)
  | SxBalance e1 => SxBalance (rn_e r e1)
  | SxThis => SxThis
  | SxExt e0 f ev args =>
      SxExt (rn_e r e0) f (match ev with Some e1 => Some (rn_e r e1) | None => None end)
        (map (rn_e r) args)
  | SxKeccak p args => SxKeccak p (map (rn_e r) args)
  end.

Definition rn_t (r : ident -> ident) (src : stup) : stup :=
  match src with TuCall e => TuCall (rn_e r e) | TuList es => TuList (map (rn_e r) es) end.

Fixpoint rn_s (r : ident -> ident) (s : sstmt) : sstmt :=
  match s with
  | SsDecl t x i => SsDecl t (r x) (option_map (rn_e r) i)
  | SsAssign lv e => SsAssign (rn_e r lv) (rn_e r e)
  | SsOpAssign op lv e => SsOpAssign op (rn_e r lv) (rn_e r e)
  | SsCall f args => SsCall f (map (rn_e r) args)
  | SsBlock ss => SsBlock (map (rn_s r) ss)
  | SsUnchecked ss => SsUnchecked (map (rn_s r) ss)
  | SsIf e s1 s2 => SsIf (rn_e r e) (rn_s r s1) (rn_s r s2)
  | SsWhile e s1 => SsWhile (rn_e r e) (rn_s r s1)
  | SsBreak | SsContinue | SsPlaceholder => s
  | SsRevert m => SsRevert (option_map (rn_e r) m)
  | SsReturn o => SsReturn (option_map (rn_e r) o)
  | SsRequire e m => SsRequire (rn_e r e) (option_map (rn_e r) m)
  | SsAssert e => SsAssert (rn_e r e)
  | SsDelete lv => SsDelete (rn_e r lv)
  | SsPush lv o => SsPush (rn_e r lv) (option_map (rn_e r) o)
  | SsPop lv => SsPop (rn_e r lv)
  | SsEmit ev args => SsEmit ev (map (rn_e r) args)
  | SsRevertErr er args => SsRevertErr er (map (rn_e r) args)
  | SsRequireErr e er args => SsRequireErr (rn_e r e) er (map (rn_e r) args)
  | SsMod ps args body =>
      SsMod (map (fun p => (r (fst p), snd p)) ps) (map (rn_e r) args) (map (rn_s r) body)
  | SsPlace ss => SsPlace (map (rn_s r) ss)
  | SsExt e0 f ev args => SsExt (rn_e r e0) f (option_map (rn_e r) ev) (map (rn_e r) args)
  | SsLow kt ea ev =>
      SsLow (match kt with LtNone => LtNone | LtDecl x => LtDecl (r x) | LtSet x => LtSet (r x) end)
        (rn_e r ea) (option_map (rn_e r) ev)
  | SsTry e0 f ev args rets body cerr cpanic call =>
      SsTry (rn_e r e0) f (option_map (rn_e r) ev) (map (rn_e r) args)
        (map (fun p => (option_map r (fst p), snd p)) rets) (map (rn_s r) body)
        (option_map (fun p => (option_map r (fst p), map (rn_s r) (snd p))) cerr)
        (option_map (fun p => (option_map r (fst p), map (rn_s r) (snd p))) cpanic)
        (option_map (map (rn_s r)) call)
  | SsDeclTup ds src => SsDeclTup (map (option_map (fun p => (r (fst p), snd p))) ds) (rn_t r src)
  | SsAssignTup xs src => SsAssignTup (map (option_map r) xs) (rn_t r src)
  | SsReturnTup es => SsReturnTup (map (rn_e r) es)
  end.

(** Substitui o [_] por [SsPlace inner]. *)
Fixpoint subst_ph (inner : list sstmt) (s : sstmt) : sstmt :=
  match s with
  | SsPlaceholder => SsPlace inner
  | SsBlock ss => SsBlock (map (subst_ph inner) ss)
  | SsUnchecked ss => SsUnchecked (map (subst_ph inner) ss)
  | SsIf e s1 s2 => SsIf e (subst_ph inner s1) (subst_ph inner s2)
  | SsWhile e s1 => SsWhile e (subst_ph inner s1)
  | _ => s
  end.

Definition find_mod (c : scontract) (m : ident) : option smod_decl :=
  find (fun d => String.eqb (smd_name d) m) (sc_mods c).

Definition renamer (pre : string) (ls : list ident) (x : ident) : ident :=
  if existsb (String.eqb x) ls then String.append pre x else x.

(** A cadeia a partir da [i]-ésima aplicação. *)
Fixpoint expand (c : scontract) (i : nat) (invs : list smod_inv) (body : list sstmt)
    : option (list sstmt) :=
  match invs with
  | [] => Some body
  | (m, args) :: rest =>
      let* d := find_mod c m in
      let* inner := expand c (S i) rest body in
      let r := renamer (String.append m (String.append "#" (String.append (nat_str i) ".")))
                       (mod_locals d) in
      Some [SsMod (map (fun p => (r (fst p), snd p)) (smd_params d)) args
                  (map (fun s => subst_ph inner (rn_s r s)) (smd_body d))]
  end.

(** Parâmetros e retornos sem nome ganham nomes ocultos distintos [#p_i] e
    [#r_i] (F13b: uma função pode ter vários retornos sem nome). *)
Fixpoint hide_names (pre : string) (i : nat) (ps : list (ident * sty)) : list (ident * sty) :=
  match ps with
  | [] => []
  | (x, t) :: ps' =>
      (if String.eqb x EmptyString then String.append pre (nat_str i) else x, t)
      :: hide_names pre (S i) ps'
  end.

Definition expand_f (c : scontract) (f : sfun_decl) : option sfun_decl :=
  let* b := expand c 1 (sf_mods f) (sf_body f) in
  Some (mkSFun (sf_name f) (hide_names "#p" 0 (sf_params f)) (hide_names "#r" 0 (sf_rets f))
          (sf_vis f) (sf_mut f) b []).

(** A função privada que confere o modificador [d] isoladamente. *)
Definition mod_check (d : smod_decl) : sfun_decl :=
  let xs := map (fun i => String.append "#" (nat_str i)) (seq 0 (List.length (smd_params d))) in
  mkSFun (String.append "#" (smd_name d)) (combine xs (map snd (smd_params d))) [] Private
         Nonpayable [SsMod (smd_params d) (map SxName xs) (map (subst_ph []) (smd_body d))] [].

Definition prep (c : scontract) : option scontract :=
  let ds := cdefs c in
  let n := List.length ds in
  let* vs := map_opt (fun v => let* i := inline_o n ds (sv_init v) in
                               Some (mkSVar (sv_name v) (sv_type v) (sv_vis v) i (sv_kind v)))
               (filter (fun v => negb (is_const v)) (sc_vars c)) in
  let* fs0 := map_opt (expand_f c) (sc_funs c) in
  let* fs := map_opt (inline_f n ds)
               (fs0 ++ map mod_check (sc_mods c) ++ flat_map const_getter (sc_vars c)) in
  let* k := match sc_ctor c with
            | None => Some None
            | Some k =>
                let* b0 := expand c 1 (sk_mods k) (sk_body k) in
                let* b := map_opt (inline_s n ds) b0 in
                Some (Some (mkSCtor (hide_names "#p" 0 (sk_params k)) b [] (sk_payable k)))
            end in
  let* rv := opt_map (fun f => let* f0 := expand_f c f in inline_f n ds f0) (sc_receive c) in
  let* fb := opt_map (fun f => let* f0 := expand_f c f in inline_f n ds f0) (sc_fallback c) in
  Some (mkSContract (sc_name c) (sc_structs c) (sc_enums c) vs fs k (sc_events c) (sc_errors c) []
          (sc_iface c) rv fb).

(** Expressões constantes: literais, outras constantes, operadores,
    conversões, [?:], índices de [bytesM], [E.V], [type(T).min/max] e
    [keccak256] de expressões constantes ([accept/40-keccak],
    [type/constant-keccak-runtime]). *)
Fixpoint const_expr (c : scontract) (e : sexpr) : bool :=
  match e with
  | SxBool _ | SxNum _ | SxHex _ _ | SxMin _ | SxMax _ | SxEnumVal _ _ | SxStr _ => true
  | SxName x => existsb (fun v => is_const v && String.eqb (sv_name v) x) (sc_vars c)
  | SxUn _ e1 | SxConv _ e1 => const_expr c e1
  | SxBin _ e1 e2 | SxAnd e1 e2 | SxOr e1 e2 | SxIndex e1 e2 =>
      const_expr c e1 && const_expr c e2
  | SxCond e0 e1 e2 => const_expr c e0 && const_expr c e1 && const_expr c e2
  | SxKeccak _ args => forallb (const_expr c) args
  | _ => false
  end.

(** F-Var, [k = const]: tipo valor ([type/constant-reference-type]), com
    inicializador ([type/constant-uninitialized]) que é uma expressão
    constante ([type/constant-not-compile-time], [type/constant-call]) e se
    elabora, fora de [unchecked], para o tipo declarado. A elaboração é a de
    [c0], o contrato depois de [prep], que tem os mesmos tipos nomeados. *)
Definition const_ok (c c0 : scontract) (H : contract) (v : svar_decl) : bool :=
  match sv_kind v with
  | VkConst =>
      negb (ext_only (sv_vis v)) &&
      match resolve c (sv_type v), sv_init v with
      | Some t, Some e =>
          wf_vty t && const_expr c e &&
          match inline_e (List.length (cdefs c)) (cdefs c) e with
          | Some e' => match elab_to c0 H false SMap.empty e' t with Some _ => true | None => false end
          | None => false
          end
      | _, _ => false
      end
  | _ => true
  end.

(** Nomes distintos (com as constantes) e nenhuma local com o nome de uma
    constante (R-SHADOW, [restrict/shadow-constant]). *)
Definition consts_ok (c : scontract) : bool :=
  tdecls_ok c &&
  forallb (fun x => negb (existsb (String.eqb x) (map fst (cdefs c)))) (local_names c).

Definition elab_contract (c : scontract) : option contract :=
  if consts_ok c then
    match prep c with
    | Some c0 =>
        match header c0 with
        | Some H => if forallb (const_ok c c0 H) (sc_vars c) then elab_contract0 c0 else None
        | None => None
        end
    | None => None
    end
  else None.

Definition elab_contract_rel (c : scontract) (c' : contract) : Prop :=
  consts_ok c = true /\
  exists c0 H, prep c = Some c0 /\ header c0 = Some H /\
               forallb (const_ok c c0 H) (sc_vars c) = true /\ elab_contract_rel0 c0 c'.

(** ** Correção das funções em relação às relações *)

Ltac some_inv :=
  repeat match goal with
  | H : Some _ = Some _ |- _ => injection H as; subst
  | H : (_, _) = (_, _) |- _ => injection H as; subst
  end.

Lemma elab_args_sound : forall D C u G es ts es' mu,
  Forall (fun e => forall r mu, elab_exp D C u G e = Some (r, mu) -> elab_e D C u G e r mu) es ->
  elab_args (elab_exp D C u G) es ts = Some (es', mu) -> elab_as D C u G es ts es' mu.
Proof.
  intros D C u G es. induction es as [|e es IH]; intros ts es' mu HF H; destruct ts;
    simpl in H; try discriminate.
  - some_inv. constructor.
  - inversion HF; subst.
    destruct (elab_exp D C u G e) as [[r mu1]|] eqn:E1; [|discriminate].
    destruct (elab_args (elab_exp D C u G) es ts) as [[es'' mu2]|] eqn:E2; [|discriminate].
    destruct (coerce_pass r t) eqn:Ec; [|discriminate]. some_inv.
    econstructor; eauto.
Qed.

Lemma elab_kargs_sound : forall D C u G p es ts es' mu,
  Forall (fun e => forall r mu, elab_exp D C u G e = Some (r, mu) -> elab_e D C u G e r mu) es ->
  elab_kargs (elab_exp D C u G) p es = Some (ts, es', mu) -> elab_ks D C u G p es ts es' mu.
Proof.
  intros D C u G p es. induction es as [|e es IH]; intros ts es' mu HF H; simpl in H.
  - some_inv. constructor.
  - inversion HF; subst.
    destruct (elab_exp D C u G e) as [[r mu1]|] eqn:E1; [|discriminate].
    destruct (elab_kargs (elab_exp D C u G) p es) as [[[ts' es''] mu2]|] eqn:E2;
      [|discriminate].
    destruct (karg p r) as [[t e']|] eqn:Ek; [|discriminate]. some_inv.
    econstructor; eauto.
Qed.

Theorem elab_exp_sound : forall D C u G e r mu,
  elab_exp D C u G e = Some (r, mu) -> elab_e D C u G e r mu.
Proof.
  intros D C u G e. induction e using sexpr_ind'; intros r' mu' Hx; simpl in Hx;
    try rename H into IHargs; rename Hx into H.
  - some_inv. constructor.
  - destruct (lit_ok z) eqn:E; [|discriminate]. some_inv. now constructor.
  - destruct (hex_ok z d) eqn:E; [|discriminate]. some_inv. now constructor.
  - destruct (SMap.get G x) eqn:E.
    + some_inv. now constructor.
    + destruct (find_var (c_vars C) x) eqn:E2; [|discriminate]. some_inv.
      now constructor.
  - some_inv. constructor.
  - destruct (elab_exp D C u G e) as [[r mu]|] eqn:E1; [|discriminate].
    destruct (elab_un u op r) eqn:E2; [|discriminate]. some_inv. econstructor; eauto.
  - destruct (elab_exp D C u G e1) as [[r1 mu1]|] eqn:E1; [|discriminate].
    destruct (elab_exp D C u G e2) as [[r2 mu2]|] eqn:E2; [|discriminate].
    destruct (elab_bin u op r1 r2) eqn:E3; [|discriminate].
    destruct (div_ok op e1 e2 e) eqn:E4; [|discriminate]. some_inv. econstructor; eauto.
  - destruct (elab_exp D C u G e1) as [[r1 mu1]|] eqn:E1; [|discriminate].
    destruct (elab_exp D C u G e2) as [[r2 mu2]|] eqn:E2; [|discriminate].
    destruct (coerce r1 TBool) eqn:E3; [|discriminate].
    destruct (coerce r2 TBool) eqn:E4; [|discriminate]. some_inv. econstructor; eauto.
  - destruct (elab_exp D C u G e1) as [[r1 mu1]|] eqn:E1; [|discriminate].
    destruct (elab_exp D C u G e2) as [[r2 mu2]|] eqn:E2; [|discriminate].
    destruct (coerce r1 TBool) eqn:E3; [|discriminate].
    destruct (coerce r2 TBool) eqn:E4; [|discriminate]. some_inv. econstructor; eauto.
  - destruct (elab_exp D C u G e1) as [[r0 mu0]|] eqn:E0; [|discriminate].
    destruct (elab_exp D C u G e2) as [[r1 mu1]|] eqn:E1; [|discriminate].
    destruct (elab_exp D C u G e3) as [[r2 mu2]|] eqn:E2; [|discriminate].
    destruct (elab_cond r0 r1 r2) eqn:E3; [|discriminate]. some_inv. econstructor; eauto.
  - destruct (elab_exp D C u G e1) as [[r1 mu1]|] eqn:E1; [|discriminate].
    destruct (elab_exp D C u G e2) as [[r2 mu2]|] eqn:E2; [|discriminate].
    econstructor; eauto.
  - destruct (resolve D t) as [t'|] eqn:Er; [|discriminate].
    destruct (elab_exp D C u G e) as [[r mu]|] eqn:E1; [|discriminate].
    destruct (elab_conv t' r) eqn:E2; [|discriminate]. some_inv. econstructor; eauto.
  - destruct (resolve D t) as [t'|] eqn:Er; [|discriminate].
    destruct (elab_min t') eqn:E; [|discriminate]. some_inv. econstructor; eauto.
  - destruct (resolve D t) as [t'|] eqn:Er; [|discriminate].
    destruct (elab_max t') eqn:E; [|discriminate]. some_inv. econstructor; eauto.
  - destruct (elab_exp D C u G e) as [[[z h|t e1'|s0] mu]|] eqn:E1; try discriminate.
    destruct (struct_name t) as [s0|] eqn:Es; [|discriminate].
    destruct (field_of D s0 fl) as [i|] eqn:Ef; [|discriminate].
    destruct (field_ty t i) as [ft|] eqn:En; [|discriminate]. some_inv. econstructor; eauto.
  - destruct (elab_enum D en v) eqn:E; [|discriminate]. some_inv. now constructor.
  - destruct (elab_exp D C u G e) as [[[z h|t e1'|s0] mu]|] eqn:E1; try discriminate.
    destruct (elem_ty t) as [et|] eqn:Ee; [some_inv; econstructor; eauto|].
    destruct (elab_field D t e1' mu "length"%string) as [rf|] eqn:Ef0.
    + unfold elab_field in Ef0. destruct (struct_name t) as [s|] eqn:Es; [|discriminate].
      destruct (field_of D s "length"%string) as [i|] eqn:Ei; [|discriminate].
      destruct (field_ty t i) as [ft|] eqn:Ef; [|discriminate].
      some_inv. eapply EL_LengthField; eauto.
    + destruct t; try discriminate.
      match type of H with context [valid_bytes ?x] => destruct (valid_bytes x) eqn:Hv end;
        [|discriminate].
      some_inv. eapply EL_LengthBytes; eauto.
  - destruct (find_fun (c_funs C) f) as [fd|] eqn:Ef.
    + destruct (ext_only (fd_vis fd)) eqn:Ex; [discriminate|].
      destruct (fd_rets fd) as [|[y t] [|]] eqn:Er; try discriminate.
      destruct (elab_args (elab_exp D C u G) args (map snd (fd_params fd))) as [[args' mu]|]
        eqn:Ea; [|discriminate].
      some_inv. econstructor; eauto using elab_args_sound.
    + destruct (resolve D (SyNamed f)) as [[| | | | | | | | | |s fs| | |]|] eqn:Er; try discriminate.
      destruct (String.eqb_spec s f) as [->|]; [|discriminate].
      destruct (mem_ok (TStruct f fs)) eqn:Hm; [|discriminate]. simpl in H.
      destruct (elab_args (elab_exp D C u G) args (map mem_of fs)) as [[args' mu]|]
        eqn:Ea; [|discriminate].
      some_inv. eapply EL_Struct; eauto using elab_args_sound.
  - destruct (resolve D t) as [et|] eqn:Er; [|discriminate].
    destruct (elab_exp D C u G e) as [[r mu]|] eqn:E1; [|discriminate].
    destruct (mem_ok (TDArray et)) eqn:Hm; [|discriminate].
    destruct (coerce r (TUint 256)) as [e'|] eqn:Ec; [|discriminate].
    some_inv. econstructor; eauto.
  - destruct (resolve D t) as [t'|] eqn:Er; [|discriminate].
    destruct (elab_exp D C u G e) as [[r mu]|] eqn:E1; [|discriminate].
    destruct (coerce r t') as [e'|] eqn:Ec; [|discriminate].
    some_inv. econstructor; eauto.
  - destruct (elab_exp D C u G e) as [[r0 mu0]|] eqn:E1; [|discriminate].
    destruct (elab_payable r0) as [r1|] eqn:Ep; [|discriminate].
    some_inv. econstructor; eauto.
  - destruct (elab_exp D C u G e) as [[r0 mu0]|] eqn:E1; [|discriminate].
    destruct (coerce r0 TAddress) as [e0|] eqn:Ec; [some_inv; econstructor; eauto|].
    destruct r0 as [z h|t e1'|s0]; [discriminate| |discriminate].
    unfold elab_field in H. destruct (struct_name t) as [s|] eqn:Es; [|discriminate].
    destruct (field_of D s "balance"%string) as [i|] eqn:Ei; [|discriminate].
    destruct (field_ty t i) as [ft|] eqn:Ef; [|discriminate].
    some_inv. eapply EL_BalanceField; eauto.
  - some_inv. constructor.
  - destruct (elab_exp D C u G e) as [[[z h|t0 e0'|s0] mu0]|] eqn:E0; try discriminate.
    destruct t0 as [| | | | | | |d| | | | | |]; try discriminate.
    destruct (find_x X d f) as [[[ps rs] m]|] eqn:Ex; [|discriminate].
    destruct (ext_ok C d ps rs) eqn:Ek; [|discriminate].
    destruct (elab_args (elab_exp D C u G) args ps) as [[args' mua]|] eqn:Ea; [|discriminate].
    destruct ev as [e1|].
    + destruct (is_payable m) eqn:Hm; [|discriminate].
      destruct m; try discriminate.
      destruct (elab_exp D C u G e1) as [[r1 mu1]|] eqn:E1; [|discriminate].
      destruct (coerce r1 (TUint 256)) as [e1'|] eqn:Ec; [|discriminate].
      destruct rs as [|t [|]]; try discriminate. some_inv.
      eapply EL_ExtV; eauto using elab_args_sound.
    + destruct rs as [|t [|]]; try discriminate. some_inv.
      eapply EL_Ext; eauto using elab_args_sound.
  - destruct (elab_kargs (elab_exp D C u G) p args) as [[[ts args'] mu]|] eqn:Ea;
      [|discriminate].
    some_inv. constructor. apply elab_kargs_sound; [exact IHargs | exact Ea].
  - some_inv. constructor.
Qed.

Theorem elab_exp_complete : forall D C u G,
  (forall e r mu, elab_e D C u G e r mu -> elab_exp D C u G e = Some (r, mu)) /\
  (forall es ts es' mu, elab_as D C u G es ts es' mu ->
     elab_args (elab_exp D C u G) es ts = Some (es', mu)) /\
  (forall p es ts es' mu, elab_ks D C u G p es ts es' mu ->
     elab_kargs (elab_exp D C u G) p es = Some (ts, es', mu)).
Proof.
  intros D C u G. apply elab_mutind; intros; simpl; try unfold elab_field;
    repeat match goal with
    | H : _ = Some _ |- _ => rewrite H; clear H
    | H : _ = None |- _ => rewrite H; clear H
    | H : _ = true |- _ => rewrite H; clear H
    | H : _ = false |- _ => rewrite H; clear H
    | H : fd_rets _ = _ |- _ => rewrite H; clear H
    | H : ?rs = [_] |- _ => subst rs
    | |- context [String.eqb ?x ?x] => rewrite String.eqb_refl
    end;
    try reflexivity.
Qed.

Corollary elab_exp_correct : forall D C u G e r mu,
  elab_exp D C u G e = Some (r, mu) <-> elab_e D C u G e r mu.
Proof.
  split; [apply elab_exp_sound|]. intro H. now apply (elab_exp_complete D C u G).
Qed.

Lemma elab_args_correct : forall D C u G es ts es' mu,
  elab_args (elab_exp D C u G) es ts = Some (es', mu) <-> elab_as D C u G es ts es' mu.
Proof.
  split.
  - apply elab_args_sound. clear. induction es; constructor; auto.
    intros. now apply elab_exp_sound.
  - intro H. now apply (elab_exp_complete D C u G).
Qed.

Lemma elab_to_correct : forall D C u G e t e',
  elab_to D C u G e t = Some e' <-> elab_to_rel D C u G e t e'.
Proof.
  unfold elab_to, elab_to_rel. split.
  - destruct (elab_exp D C u G e) as [[r mu]|] eqn:E; [|discriminate].
    intro. exists r, mu. split; auto. now apply elab_exp_sound.
  - intros (r & mu & H1 & H2). apply elab_exp_correct in H1. now rewrite H1.
Qed.

Lemma elab_msg_correct : forall D C u G m m',
  elab_msg D C u G m = Some m' <-> elab_msg_rel D C u G m m'.
Proof.
  intros D C u G [e|] [e'|]; unfold elab_msg, elab_msg_rel.
  - rewrite <- elab_to_correct.
    destruct (elab_to D C u G e TString) as [e1|]; split; intro H; try discriminate; congruence.
  - destruct (elab_to D C u G e TString); split; intro H; try discriminate; contradiction.
  - split; intro H; [discriminate | contradiction].
  - split; auto.
Qed.

Lemma elab_store_correct : forall D C u G e t e',
  elab_store D C u G e t = Some e' <-> elab_store_rel D C u G e t e'.
Proof.
  unfold elab_store, elab_store_rel. split.
  - destruct (elab_exp D C u G e) as [[r mu]|] eqn:E; [|discriminate].
    intro. exists r, mu. split; auto. now apply elab_exp_sound.
  - intros (r & mu & H1 & H2). apply elab_exp_correct in H1. now rewrite H1.
Qed.

Lemma map_opt_correct : forall {A B} (f : A -> option B) (R : A -> B -> Prop),
  (forall x y, f x = Some y <-> R x y) ->
  forall l l', map_opt f l = Some l' <-> Forall2 R l l'.
Proof.
  intros A B f R HR l. induction l as [|x l IH]; intros l'; simpl.
  - split; [intro; some_inv; constructor | intro H; inversion H; reflexivity].
  - split.
    + destruct (f x) eqn:E1; [|discriminate].
      destruct (map_opt f l) eqn:E2; [|discriminate]. intro. some_inv.
      constructor; [now apply HR | now apply IH].
    + intro H. inversion H; subst. apply HR in H2. apply IH in H4. now rewrite H2, H4.
Qed.

(** Tuplas (F13b). *)
Lemma elab_list_correct : forall D C u G es rs,
  elab_list D C u G es = Some rs <-> Forall2 (fun e r => exists mu, elab_e D C u G e r mu) es rs.
Proof.
  intros D C u G. unfold elab_list. apply map_opt_correct. intros e r. split.
  - destruct (elab_exp D C u G e) as [[r0 mu]|] eqn:E; [|discriminate]. intro. some_inv.
    exists mu. now apply elab_exp_correct.
  - intros [mu H]. apply elab_exp_correct in H. now rewrite H.
Qed.

Lemma elab_tgts_correct : forall D C u G xs tgts,
  map_opt (elab_tgt D C u G) xs = Some tgts <-> Forall2 (tgt_rel D C u G) xs tgts.
Proof.
  intros D C u G. apply map_opt_correct. intros [x|] p; unfold elab_tgt, tgt_rel.
  - split.
    + destruct (elab_exp D C u G (SxName x)) as [[[z h|t lv|s_] mu]|] eqn:E; try discriminate.
      intro. some_inv. exists mu. now apply elab_exp_correct.
    + destruct p as [[lv t]|]; [|tauto]. intros [mu H]. apply elab_exp_correct in H. now rewrite H.
  - split; [intro; some_inv; exact I | destruct p; [tauto | reflexivity]].
Qed.

Lemma elab_tcall_correct : forall D C u G e xs s rts,
  elab_tcall D C u G e xs = Some (s, rts) <-> elab_tc D C u G e xs s rts.
Proof.
  intros D C u G e xs s rts. split.
  - unfold elab_tcall. intro H. destruct e; try discriminate.
    + destruct (find_fun (c_funs C) f) as [fd|] eqn:Ef; [|discriminate].
      destruct (elab_args (elab_exp D C u G) args (map snd (fd_params fd))) as [[args' mu]|] eqn:Ea;
        [|discriminate].
      some_inv. eapply ETC_Call; [exact Ef | apply elab_args_correct; exact Ea].
    + destruct (elab_exp D C u G e) as [[[z h|t0 e0'|s_] mu0]|] eqn:E0; try discriminate.
      destruct t0 as [| | | | | | |d| | | | | |]; try discriminate.
      destruct (find_x X d f) as [[[ps rs] m]|] eqn:Ex; [|discriminate].
      destruct (ext_ok C d ps rs) eqn:Ek; [|discriminate].
      destruct (elab_args (elab_exp D C u G) args ps) as [[args' mua]|] eqn:Ea; [|discriminate].
      apply elab_exp_correct in E0. apply elab_args_correct in Ea.
      destruct ev as [e1|].
      * destruct (is_payable m) eqn:Hm; [|discriminate]. destruct m; try discriminate.
        destruct (elab_exp D C u G e1) as [[r1 mu1]|] eqn:E1; [|discriminate].
        destruct (coerce r1 (TUint 256)) as [e1'|] eqn:Ec; [|discriminate].
        apply elab_exp_correct in E1. some_inv. eapply ETC_ExtV; eauto.
      * some_inv. eapply ETC_Ext; eauto.
  - intro H. inversion H; subst; simpl.
    + rewrite H0. apply elab_args_correct in H1. now rewrite H1.
    + apply elab_exp_correct in H0. apply elab_args_correct in H3. now rewrite H0, H1, H2, H3.
    + apply elab_exp_correct in H0. apply elab_exp_correct in H3. apply elab_args_correct in H5.
      now rewrite H0, H1, H2, H5, H3, H4.
Qed.

Lemma elab_decltup_sound : forall D C k G s ss1 G1,
  elab_decltup D C k G s = Some (ss1, G1) ->
  exists ds src, s = SsDeclTup ds src /\ elab_dt D C (k_unck k) G ds src ss1 G1.
Proof.
  intros D C k G s ss1 G1 H. unfold elab_decltup in H. destruct s; try discriminate.
  exists ds, src. split; [reflexivity|].
  destruct (resolve_ds D ds) as [ds'|] eqn:Er; [|discriminate].
  destruct src as [e|es].
  - destruct (elab_tcall D C (k_unck k) G e (dbinds ds')) as [[s1 rts]|] eqn:Et; [|discriminate].
    destruct (call_decls ds' rts) as [ss|] eqn:Ec; [|discriminate]. some_inv.
    eapply EDT_Call; eauto. now apply elab_tcall_correct.
  - destruct (elab_list D C (k_unck k) G es) as [rs|] eqn:El; [|discriminate].
    destruct (decl_list C ds' rs) as [ss|] eqn:Ed; [|discriminate]. some_inv.
    eapply EDT_List; eauto. now apply elab_list_correct.
Qed.

Lemma elab_decltup_complete : forall D C k G ds src ss1 G1,
  elab_dt D C (k_unck k) G ds src ss1 G1 ->
  elab_decltup D C k G (SsDeclTup ds src) = Some (ss1, G1).
Proof.
  intros D C k G ds src ss1 G1 H. inversion H; subst; unfold elab_decltup; rewrite H0.
  - apply elab_list_correct in H1. now rewrite H1, H2.
  - apply elab_tcall_correct in H1. now rewrite H1, H2.
Qed.

Lemma elab_seq_sound : forall D C ss k G ss' G',
  Forall (fun s => forall k G s' G', elab_stmt D C k G s = Some (s', G') ->
                                     elab_s D C k G s s' G') ss ->
  elab_seq (elab_stmt D C) (elab_decltup D C) k G ss = Some (ss', G') -> elab_ss D C k G ss ss' G'.
Proof.
  induction ss as [|s ss IH]; intros k G ss' G' HF H; simpl in H.
  - some_inv. constructor.
  - inversion HF; subst.
    destruct (elab_stmt D C k G s) as [[s1 G1]|] eqn:E1.
    + destruct (elab_seq (elab_stmt D C) (elab_decltup D C) k G1 ss) as [[ss2 G2]|] eqn:E2;
        [|discriminate].
      some_inv. econstructor; eauto.
    + destruct (elab_decltup D C k G s) as [[ss1 G1]|] eqn:E3; [|discriminate].
      destruct (elab_seq (elab_stmt D C) (elab_decltup D C) k G1 ss) as [[ss2 G2]|] eqn:E2;
        [|discriminate].
      some_inv. apply elab_decltup_sound in E3 as (ds & src & -> & Hd).
      eapply ESS_DeclTup; eauto.
Qed.

Lemma elab_assign_sound : forall D C u G lv e s,
  elab_assign D C u G lv e = Some s ->
  exists t lv' mu e', s = SAssign lv' e' /\ elab_e D C u G lv (RExp t lv') mu /\
                      elab_store_rel D C u G e t e'.
Proof.
  unfold elab_assign. intros D C u G lv e s H.
  destruct (elab_exp D C u G lv) as [[[z h|t lv'|s_] mu]|] eqn:E; try discriminate.
  destruct (elab_store D C u G e t) as [e'|] eqn:E2; [|discriminate]. some_inv.
  exists t, lv', mu, e'. split; [reflexivity|]. split.
  - now apply elab_exp_sound.
  - now apply elab_store_correct.
Qed.

Lemma elab_opassign_sound : forall D C u G op lv e s,
  elab_opassign D C u G op lv e = Some s ->
  exists t lv' mu op' t' m l e2, s = SOpAssign op' t' m l e2 /\ elab_e D C u G lv (RExp t lv') mu /\
                      elab_to_rel D C u G (SxBin op lv e) t (EBin op' t' m l e2).
Proof.
  unfold elab_opassign. intros D C u G op lv e s H.
  destruct (elab_exp D C u G lv) as [[[z h|t lv'|s_] mu]|] eqn:E; try discriminate.
  destruct (elab_to D C u G (SxBin op lv e) t) as [e'|] eqn:E2; [|discriminate].
  destruct e'; try discriminate. some_inv.
  match goal with
  | H : elab_to _ _ _ _ _ _ = Some (EBin ?o ?tt ?mm ?ll ?ee) |- _ =>
      exists t, lv', mu, o, tt, mm, ll, ee
  end.
  split; [reflexivity|]. split.
  - now apply elab_exp_sound.
  - now apply elab_to_correct.
Qed.

Lemma seq_opt : forall D C k G (o : option (list sstmt)),
  match o with Some b => elab_seq (elab_stmt D C) (elab_decltup D C) k G b | None => Some ([], G) end =
  elab_seq (elab_stmt D C) (elab_decltup D C) k G (sopt_body o).
Proof. intros D C k G [b|]; reflexivity. Qed.

Lemma seq_popt : forall D C k G (o : option (option ident * list sstmt)),
  match o with Some (_, b) => elab_seq (elab_stmt D C) (elab_decltup D C) k (spbind G o) b | None => Some ([], G) end =
  elab_seq (elab_stmt D C) (elab_decltup D C) k (spbind G o) (spbody o).
Proof. intros D C k G [[x b]|]; reflexivity. Qed.

Lemma seq_eopt : forall D C k G (o : option (option ident * list sstmt)),
  match o with Some (_, b) => elab_seq (elab_stmt D C) (elab_decltup D C) k (sebind G o) b | None => Some ([], G) end =
  elab_seq (elab_stmt D C) (elab_decltup D C) k (sebind G o) (spbody o).
Proof. intros D C k G [[x b]|]; reflexivity. Qed.

Lemma elab_ext_s_sound : forall D C k G e0 f ev args s' G',
  elab_ext_s D C (k_unck k) G e0 f ev args = Some (s', G') ->
  elab_s D C k G (SsExt e0 f ev args) s' G' /\ G' = G.
Proof.
  intros D C k G e0 f ev args s' G' H. unfold elab_ext_s in H.
  destruct (elab_exp D C (k_unck k) G e0) as [[[z h|t0 e0'|s_] mu0]|] eqn:E0; try discriminate.
  destruct t0 as [| | | | | | |d| | | | | |]; try discriminate.
  destruct (find_x X d f) as [[[ps rs] m]|] eqn:Ex; [|discriminate].
  destruct (ext_ok C d ps rs) eqn:Ek; [|discriminate].
  destruct (elab_args (elab_exp D C (k_unck k) G) args ps) as [[args' mua]|] eqn:Ea;
    [|discriminate].
  apply elab_exp_sound in E0. apply elab_args_correct in Ea.
  destruct ev as [e1|].
  - destruct (is_payable m) eqn:Hm; [|discriminate].
    destruct m; try discriminate.
    destruct (elab_exp D C (k_unck k) G e1) as [[r1 mu1]|] eqn:E1; [|discriminate].
    destruct (coerce r1 (TUint 256)) as [e1'|] eqn:Ec; [|discriminate].
    apply elab_exp_sound in E1. some_inv. split; [eapply ES_ExtV; eauto | reflexivity].
  - some_inv. split; [eapply ES_Ext; eauto | reflexivity].
Qed.

Theorem elab_stmt_sound : forall D C s k G s' G',
  elab_stmt D C k G s = Some (s', G') -> elab_s D C k G s s' G'.
Proof.
  intros D C s. induction s using sstmt_ind'; intros k G s' G' Hx; simpl in Hx;
    try rename H into IHss; rename Hx into H.
  - destruct (resolve_l D t) as [t'|] eqn:Er; [|destruct init; discriminate].
    destruct init as [e|].
    + destruct (elab_to D C (k_unck k) G e t') eqn:E; [|discriminate]. some_inv.
      econstructor; eauto. now apply elab_to_correct.
    + some_inv. now constructor.
  - destruct (elab_assign D C (k_unck k) G lv e) eqn:E; [|discriminate]. some_inv.
    apply elab_assign_sound in E as (t & lv' & mu & e' & -> & H1 & H2). econstructor; eauto.
  - destruct (elab_opassign D C (k_unck k) G op lv e) eqn:E; [|discriminate].
    some_inv.
    apply elab_opassign_sound in E as (t & lv' & mu & op' & t' & m & l & e2 & -> & H1 & H2).
    econstructor; eauto.
  - destruct (find_fun (c_funs C) f) as [fd|] eqn:Ef; [|discriminate].
    destruct (elab_args (elab_exp D C (k_unck k) G) args (map snd (fd_params fd)))
      as [[args' mu]|] eqn:Ea; [|discriminate].
    some_inv. eapply ES_Call; [exact Ef | apply elab_args_correct; exact Ea].
  - destruct (elab_seq (elab_stmt D C) (elab_decltup D C) k G ss) as [[ss' G1]|] eqn:E; [|discriminate].
    some_inv. econstructor. eapply elab_seq_sound; eauto.
  - destruct (elab_seq (elab_stmt D C) (elab_decltup D C) (set_unck k) G ss) as [[ss' G1]|] eqn:E;
      [|discriminate].
    some_inv. econstructor. eapply elab_seq_sound; eauto.
  - destruct (elab_to D C (k_unck k) G e TBool) eqn:E; [|discriminate].
    destruct (elab_stmt D C k G s1) as [[s1' G1]|] eqn:E1; [|discriminate].
    destruct (elab_stmt D C k G s2) as [[s2' G2]|] eqn:E2; [|discriminate].
    some_inv. econstructor; eauto. now apply elab_to_correct.
  - destruct (elab_to D C (k_unck k) G e TBool) eqn:E; [|discriminate].
    destruct (elab_stmt D C (set_loop k) G s) as [[s1' G1]|] eqn:E1; [|discriminate].
    some_inv. econstructor; eauto. now apply elab_to_correct.
  - some_inv. constructor.
  - some_inv. constructor.
  - destruct e as [e|].
    + destruct (k_rets k) as [|[y t] [|p rest]] eqn:Er; try discriminate.
      * destruct (elab_to D C (k_unck k) G e t) eqn:E; [|discriminate]. some_inv.
        econstructor; eauto. now apply elab_to_correct.
      * cbn [Nat.leb Datatypes.length] in H.
        match type of H with context [elab_tcall ?D ?C ?u ?G ?e ?xs] =>
          destruct (elab_tcall D C u G e xs) as [[s1 rts]|] eqn:Et; [|discriminate] end.
        match type of H with context [return_call ?s1 ?rs ?rts] =>
          destruct (return_call s1 rs rts) as [s0|] eqn:Ec; [|discriminate] end.
        some_inv. apply elab_tcall_correct in Et.
        eapply ES_ReturnCall; rewrite Er; [simpl; lia | exact Et | exact Ec].
    + destruct (k_rets k) eqn:Er; [|discriminate]. some_inv. now constructor.
  - destruct (elab_to D C (k_unck k) G e TBool) eqn:E; [|discriminate].
    destruct (elab_msg D C (k_unck k) G m) as [m'|] eqn:Em; [|discriminate]. some_inv.
    constructor; [now apply elab_to_correct | now apply elab_msg_correct].
  - destruct (elab_msg D C (k_unck k) G m) as [m'|] eqn:Em; [|discriminate]. some_inv.
    constructor. now apply elab_msg_correct.
  - destruct (elab_to D C (k_unck k) G e TBool) eqn:E; [|discriminate]. some_inv.
    constructor. now apply elab_to_correct.
  - destruct (elab_exp D C (k_unck k) G lv) as [[[z h|t lv'|s_] mu]|] eqn:E; try discriminate.
    some_inv. econstructor. apply elab_exp_sound. exact E.
  - destruct e as [e|];
      destruct (elab_exp D C (k_unck k) G lv) as [[[z h|t lv'|s_] mu]|] eqn:E; try discriminate.
    + destruct (elem_ty t) as [et|] eqn:Ee.
      * destruct (elab_store D C (k_unck k) G e et) eqn:E2; [|discriminate]. some_inv.
        eapply ES_Push; [apply elab_exp_sound; exact E | exact Ee | now apply elab_store_correct].
      * destruct (is_cty t) eqn:Ec; [|discriminate].
        destruct t; simpl in Ec; try discriminate.
        destruct (elab_ext_s_sound D C k G lv "push"%string None [e] s' G' H) as [Hs ->].
        eapply ES_PushExt; [apply elab_exp_sound; exact E | exact Hs].
    + destruct (is_cty t) eqn:Ec.
      * destruct t; simpl in Ec; try discriminate.
        destruct (elab_ext_s_sound D C k G lv "push"%string None [] s' G' H) as [Hs ->].
        eapply ES_Push0Ext; [apply elab_exp_sound; exact E | exact Hs].
      * some_inv. eapply ES_Push0; [apply elab_exp_sound; exact E | exact Ec].
  - destruct (elab_exp D C (k_unck k) G lv) as [[[z h|t lv'|s_] mu]|] eqn:E; try discriminate.
    destruct (is_cty t) eqn:Ec.
    + destruct t; simpl in Ec; try discriminate.
      destruct (elab_ext_s_sound D C k G lv "pop"%string None [] s' G' H) as [Hs ->].
      eapply ES_PopExt; [apply elab_exp_sound; exact E | exact Hs].
    + some_inv. eapply ES_Pop; [apply elab_exp_sound; exact E | exact Ec].
  - destruct (find_event (c_events C) ev) as [ed|] eqn:Ef; [|discriminate].
    destruct (elab_args (elab_exp D C (k_unck k) G) args (map fst (ev_params ed)))
      as [[args' mu]|] eqn:Ea; [|discriminate].
    some_inv. eapply ES_Emit; [exact Ef | apply elab_args_correct; exact Ea].
  - destruct (find_error (c_errors C) er) as [ed|] eqn:Ef; [|discriminate].
    destruct (elab_args (elab_exp D C (k_unck k) G) args (er_params ed))
      as [[args' mu]|] eqn:Ea; [|discriminate].
    some_inv. eapply ES_RevertErr; [exact Ef | apply elab_args_correct; exact Ea].
  - destruct (elab_to D C (k_unck k) G e TBool) as [e'|] eqn:E; [|discriminate].
    destruct (find_error (c_errors C) er) as [ed|] eqn:Ef; [|discriminate].
    destruct (elab_args (elab_exp D C (k_unck k) G) args (er_params ed))
      as [[args' mu]|] eqn:Ea; [|discriminate].
    some_inv. eapply ES_RequireErr; [now apply elab_to_correct | exact Ef
                                    | apply elab_args_correct; exact Ea].
  - discriminate.
  - destruct (resolve_params D ps) as [ps'|] eqn:Er; [|discriminate].
    destruct (elab_args (elab_exp D C (k_unck k) G) args (map snd ps')) as [[args' mu]|] eqn:Ea;
      [|discriminate].
    destruct (elab_seq (elab_stmt D C) (elab_decltup D C) (kmod k) (tenv_of G ps') body) as [[body' G1]|] eqn:Eb;
      [|discriminate].
    some_inv. eapply ES_Mod; [exact Er | apply elab_args_correct; exact Ea
                             | eapply elab_seq_sound; eauto].
  - destruct (k_mod k) as [[rs c]|] eqn:Em; [|discriminate].
    destruct (elab_seq (elab_stmt D C) (elab_decltup D C) (kplace rs c) G ss) as [[ss' G1]|] eqn:E; [|discriminate].
    some_inv. eapply ES_Place; [exact Em | eapply elab_seq_sound; eauto].
  - exact (proj1 (elab_ext_s_sound D C k G e0 f ev args s' G' H)).
  - destruct (elab_exp D C (k_unck k) G ea) as [[ra mua]|] eqn:E0; [|discriminate].
    destruct (coerce ra TAddress) as [ea'|] eqn:Ec; [|discriminate].
    apply elab_exp_sound in E0.
    destruct ev as [e1|].
    + destruct (elab_exp D C (k_unck k) G e1) as [[r1 mu1]|] eqn:E1; [|discriminate].
      destruct (coerce r1 (TUint 256)) as [e1'|] eqn:Ec1; [|discriminate].
      apply elab_exp_sound in E1. some_inv. eapply ES_LowV; eauto.
    + some_inv. eapply ES_Low; eauto.
  - rewrite !seq_opt, seq_popt, seq_eopt in H.
    destruct (elab_exp D C (k_unck k) G e0) as [[[z h|t0 e0'|s_] mu0]|] eqn:E0; try discriminate.
    destruct t0 as [| | | | | | |d| | | | | |]; try discriminate.
    destruct (find_x X d f) as [[[ps rs] m]|] eqn:Ex; [|discriminate].
    destruct (ext_ok C d ps rs) eqn:Ek; [|discriminate].
    destruct (try_rets_ok D rets rs) eqn:Ert; [|discriminate]. simpl in H.
    destruct (elab_args (elab_exp D C (k_unck k) G) args ps) as [[args' mua]|] eqn:Ea;
      [|discriminate].
    apply elab_exp_sound in E0. apply elab_args_correct in Ea.
    assert (Hev : exists ev', (match ev with
                  | None => Some None
                  | Some e1 =>
                      if is_payable m then
                        match elab_exp D C (k_unck k) G e1 with
                        | Some (r1, _) =>
                            match coerce r1 (TUint 256) with
                            | Some e1' => Some (Some e1')
                            | None => None
                            end
                        | None => None
                        end
                      else None
                  end) = Some ev').
    { destruct (match ev with
                | None => Some None
                | Some e1 =>
                    if is_payable m then
                      match elab_exp D C (k_unck k) G e1 with
                      | Some (r1, _) =>
                          match coerce r1 (TUint 256) with
                          | Some e1' => Some (Some e1')
                          | None => None
                          end
                      | None => None
                      end
                    else None
                end) as [ev'|]; [eauto | discriminate]. }
    destruct Hev as [ev' Hev]. rewrite Hev in H.
    destruct (elab_seq (elab_stmt D C) (elab_decltup D C) k (tenv_opt G (map fst rets) rs) body) as [[body' G1]|] eqn:Eb;
      [|discriminate].
    destruct (elab_seq (elab_stmt D C) (elab_decltup D C) k (sebind G cerr) (spbody cerr)) as [[be Ge]|] eqn:Ee;
      [|discriminate].
    destruct (elab_seq (elab_stmt D C) (elab_decltup D C) k (spbind G cpanic) (spbody cpanic)) as [[bp Gp]|] eqn:Ep;
      [|discriminate].
    destruct (elab_seq (elab_stmt D C) (elab_decltup D C) k G (sopt_body call)) as [[ba Ga]|] eqn:Eca;
      [|discriminate].
    injection H as <- <-.
    assert (Hb : elab_ss D C k (tenv_opt G (map fst rets) rs) body body' G1)
      by (eapply elab_seq_sound; eauto).
    assert (Hbe : elab_ss D C k (sebind G cerr) (spbody cerr) be Ge).
    { eapply elab_seq_sound; [|exact Ee]. destruct cerr as [[x b]|]; simpl;
        [apply (H0 x b); reflexivity | constructor]. }
    assert (Hbp : elab_ss D C k (spbind G cpanic) (spbody cpanic) bp Gp).
    { eapply elab_seq_sound; [|exact Ep]. destruct cpanic as [[x b]|]; simpl;
        [apply (H1 x b); reflexivity | constructor]. }
    assert (Hba : elab_ss D C k G (sopt_body call) ba Ga).
    { eapply elab_seq_sound; [|exact Eca]. destruct call as [b|]; simpl; [apply H2; reflexivity | constructor]. }
    destruct ev as [e1|].
    + destruct (is_payable m) eqn:Hm; [|discriminate]. destruct m; try discriminate.
      destruct (elab_exp D C (k_unck k) G e1) as [[r1 mu1]|] eqn:E1; [|discriminate].
      destruct (coerce r1 (TUint 256)) as [e1'|] eqn:Ec1; [|discriminate].
      injection Hev as <-. apply elab_exp_sound in E1.
      eapply ES_TryV; eauto.
    + injection Hev as <-. eapply ES_Try; eauto.
  - (* SsDeclTup: só numa sequência *) discriminate.
  - (* SsAssignTup *)
    destruct (nodupb (somes xs)) eqn:Hn; [|discriminate].
    destruct (map_opt (elab_tgt D C (k_unck k) G) xs) as [tgts|] eqn:Et; [|discriminate].
    apply elab_tgts_correct in Et. destruct src as [e|es].
    + destruct (elab_tcall D C (k_unck k) G e (tmp_binds 0 xs)) as [[s1 rts]|] eqn:Ec;
        [|discriminate].
      destruct (assign_call s1 tgts rts) as [s0|] eqn:Ea; [|discriminate]. some_inv.
      apply elab_tcall_correct in Ec. eapply ES_AssignTupC; eauto.
    + destruct (elab_list D C (k_unck k) G es) as [rs|] eqn:El; [|discriminate].
      destruct (assign_list C tgts rs) as [s0|] eqn:Ea; [|discriminate]. some_inv.
      apply elab_list_correct in El. eapply ES_AssignTupL; eauto.
  - (* SsReturnTup *)
    destruct (elab_list D C (k_unck k) G es) as [rs|] eqn:El; [|discriminate].
    destruct (return_list C (k_rets k) rs) as [s0|] eqn:Ea; [|discriminate]. some_inv.
    apply elab_list_correct in El. eapply ES_ReturnTup; eauto.
Qed.

Lemma complete_assigntupL : forall D C k G xs es tgts rs s',
  nodupb (somes xs) = true -> Forall2 (tgt_rel D C (k_unck k) G) xs tgts ->
  Forall2 (fun e r => exists mu, elab_e D C (k_unck k) G e r mu) es rs ->
  assign_list C tgts rs = Some s' ->
  elab_stmt D C k G (SsAssignTup xs (TuList es)) = Some (s', G).
Proof.
  intros D C k G xs es tgts rs s' Hn Ht Hl Ha. simpl. rewrite Hn.
  apply elab_tgts_correct in Ht. apply elab_list_correct in Hl. now rewrite Ht, Hl, Ha.
Qed.

Lemma complete_assigntupC : forall D C k G xs e tgts s rts s',
  nodupb (somes xs) = true -> Forall2 (tgt_rel D C (k_unck k) G) xs tgts ->
  elab_tc D C (k_unck k) G e (tmp_binds 0 xs) s rts ->
  assign_call s tgts rts = Some s' ->
  elab_stmt D C k G (SsAssignTup xs (TuCall e)) = Some (s', G).
Proof.
  intros D C k G xs e tgts s rts s' Hn Ht Hc Ha. simpl. rewrite Hn.
  apply elab_tgts_correct in Ht. apply elab_tcall_correct in Hc. now rewrite Ht, Hc, Ha.
Qed.

Lemma complete_returntup : forall D C k G es rs s',
  Forall2 (fun e r => exists mu, elab_e D C (k_unck k) G e r mu) es rs ->
  return_list C (k_rets k) rs = Some s' ->
  elab_stmt D C k G (SsReturnTup es) = Some (s', G).
Proof.
  intros D C k G es rs s' Hl Hr. simpl. apply elab_list_correct in Hl. now rewrite Hl, Hr.
Qed.

Lemma complete_returncall : forall D C k G e s rts s',
  (2 <= List.length (k_rets k))%nat ->
  elab_tc D C (k_unck k) G e (ret_binds (k_rets k)) s rts ->
  return_call s (k_rets k) rts = Some s' ->
  elab_stmt D C k G (SsReturn (Some e)) = Some (s', G).
Proof.
  intros D C k G e s rts s' Hl Ht Hr. apply elab_tcall_correct in Ht. simpl.
  destruct (k_rets k) as [|[y t] [|p rest]] eqn:Er; simpl in Hl; try lia.
  cbn [Nat.leb Datatypes.length]. rewrite Ht, Hr. reflexivity.
Qed.

Lemma complete_decltup : forall D C k G ds src ss1 G1 ss ss' G2,
  elab_dt D C (k_unck k) G ds src ss1 G1 ->
  elab_seq (elab_stmt D C) (elab_decltup D C) k G1 ss = Some (ss', G2) ->
  elab_seq (elab_stmt D C) (elab_decltup D C) k G (SsDeclTup ds src :: ss) = Some (ss1 ++ ss', G2).
Proof.
  intros D C k G ds src ss1 G1 ss ss' G2 Hd Hs. cbn [elab_seq].
  replace (elab_stmt D C k G (SsDeclTup ds src)) with (@None (stmt * tenv)) by reflexivity.
  rewrite (elab_decltup_complete D C k G ds src ss1 G1 Hd), Hs. reflexivity.
Qed.

Theorem elab_stmt_complete : forall D C,
  (forall k G s s' G', elab_s D C k G s s' G' -> elab_stmt D C k G s = Some (s', G')) /\
  (forall k G ss ss' G', elab_ss D C k G ss ss' G' ->
     elab_seq (elab_stmt D C) (elab_decltup D C) k G ss = Some (ss', G')).
Proof.
  intros D C. apply elab_s_mutind; intros;
    first [ eapply complete_assigntupL; eassumption | eapply complete_assigntupC; eassumption
          | eapply complete_returntup; eassumption | eapply complete_returncall; eassumption
          | eapply complete_decltup; eassumption | idtac ];
    simpl; try unfold elab_assign; try unfold elab_opassign;
    try unfold elab_ext_s;
    repeat rewrite seq_opt; rewrite ?seq_popt; rewrite ?seq_eopt;
    repeat match goal with
    | H : elab_stmt _ _ _ _ (SsExt _ _ _ _) = _ |- _ => simpl in H; unfold elab_ext_s in H; revert H
    | H : elab_to_rel _ _ _ _ _ _ _ |- _ => apply elab_to_correct in H; rewrite H; clear H
    | H : elab_store_rel _ _ _ _ _ _ _ |- _ => apply elab_store_correct in H; rewrite H; clear H
    | H : elab_msg_rel _ _ _ _ _ _ |- _ => apply elab_msg_correct in H; rewrite H; clear H
    | H : elab_as _ _ _ _ _ _ _ _ |- _ => apply elab_args_correct in H; rewrite H; clear H
    | H : elab_e _ _ _ _ _ _ _ |- _ => apply elab_exp_correct in H
    | H : _ = Some _ |- _ => rewrite H; clear H
    | H : k_rets _ = _ |- _ => rewrite H; clear H
    | H : ext_ok _ _ _ _ = true |- _ => rewrite H; clear H
    | H : try_rets_ok _ _ _ = true |- _ => rewrite H; clear H
    | H : is_cty _ = false |- _ => rewrite H; clear H
    end; try reflexivity;
    try (intro Hext; exact Hext).
Qed.

Lemma elab_seq_correct : forall D C k G ss ss' G',
  elab_seq (elab_stmt D C) (elab_decltup D C) k G ss = Some (ss', G') <-> elab_ss D C k G ss ss' G'.
Proof.
  split.
  - apply elab_seq_sound. clear. induction ss; constructor; auto.
    intros. now apply elab_stmt_sound.
  - intro H. now apply (elab_stmt_complete D C).
Qed.



Lemma elab_var_correct : forall c H v v',
  elab_var c H v = Some v' <-> elab_var_rel c H v v'.
Proof.
  unfold elab_var, elab_var_rel. intros c H v v'. split.
  - destruct (resolve c (sv_type v)) as [t|] eqn:Er; [|discriminate].
    destruct (sv_init v) as [e|].
    + destruct (elab_to c H false SMap.empty e t) as [e'|] eqn:E; [|discriminate].
      intro. some_inv. exists t. split; auto. exists e'. split; auto.
      now apply elab_to_correct.
    + intro. some_inv. eauto.
  - intros (t & Er & Hv). rewrite Er. destruct (sv_init v) as [e|].
    + destruct Hv as (e' & H1 & ->). apply elab_to_correct in H1. now rewrite H1.
    + now subst.
Qed.

Lemma elab_fun_correct : forall c H f f',
  elab_fun c H f = Some f' <-> elab_fun_rel c H f f'.
Proof.
  unfold elab_fun, elab_fun_rel. intros c H f f'. split.
  - destruct (resolve_params c (sf_params f)) as [ps|] eqn:E1; [|discriminate].
    destruct (resolve_params c (sf_rets f)) as [rs|] eqn:E2; [|discriminate].
    match goal with |- context [elab_seq ?a ?b ?cc ?d] =>
      destruct (elab_seq a b cc d) as [[body G']|] eqn:E end; [|discriminate].
    intro. some_inv. exists ps, rs, body, G'. repeat split; auto.
    now apply elab_seq_correct.
  - intros (ps & rs & body & G' & E1 & E2 & Hb & ->). rewrite E1, E2.
    apply elab_seq_correct in Hb. now rewrite Hb.
Qed.

Lemma elab_ctor_correct : forall c H k k',
  elab_ctor c H k = Some k' <-> elab_ctor_rel c H k k'.
Proof.
  unfold elab_ctor, elab_ctor_rel. intros c H k k'. split.
  - destruct (resolve_params c (sk_params k)) as [ps|] eqn:E1; [|discriminate].
    match goal with |- context [elab_seq ?a ?b ?cc ?d] =>
      destruct (elab_seq a b cc d) as [[body G']|] eqn:E end; [|discriminate].
    intro. some_inv. exists ps, body, G'. repeat split; auto.
    now apply elab_seq_correct.
  - intros (ps & body & G' & E1 & Hb & ->). rewrite E1.
    apply elab_seq_correct in Hb. now rewrite Hb.
Qed.

Lemma elab_contract0_correct : forall c c',
  elab_contract0 c = Some c' <-> elab_contract_rel0 c c'.
Proof.
  intros c c'. unfold elab_contract0, elab_contract_rel0.
  destruct (tdecls_ok c) eqn:Ht; [|split; [discriminate | intros [Hf _]; discriminate]].
  destruct (header c) as [H|] eqn:Eh;
    [|split; [discriminate | intros [_ [H' [Hh _]]]; discriminate]].
  pose proof (map_opt_correct _ _ (elab_var_correct c H)) as Hv.
  pose proof (map_opt_correct _ _ (elab_fun_correct c H)) as Hf.
  pose proof (opt_map_correct _ _ (elab_fun_correct c H)) as Ho.
  split.
  - destruct (map_opt (elab_var c H) (sc_vars c)) as [vs|] eqn:E1; [|discriminate].
    destruct (map_opt (elab_fun c H) (sc_funs c)) as [fs|] eqn:E2; [|discriminate].
    destruct (opt_map (elab_fun c H) (sc_receive c)) as [rv|] eqn:E4;
      [|destruct (sc_ctor c); [destruct (elab_ctor c H s)|]; discriminate].
    destruct (opt_map (elab_fun c H) (sc_fallback c)) as [fb|] eqn:E5;
      [|destruct (sc_ctor c); [destruct (elab_ctor c H s)|]; discriminate].
    apply Ho in E4. apply Ho in E5.
    destruct (sc_ctor c) as [k|] eqn:Ek.
    + destruct (elab_ctor c H k) as [k'|] eqn:E3; [|discriminate].
      intro. some_inv. split; [reflexivity|]. exists H. simpl. repeat split; auto.
      * now apply Hv.
      * now apply Hf.
      * now apply elab_ctor_correct.
    + intro. some_inv. split; [reflexivity|]. exists H. simpl.
      repeat split; auto; [now apply Hv | now apply Hf].
  - destruct c' as [n vs fs k' evs ers rv fb]. simpl.
    intros (_ & H0 & Eh0 & -> & H1 & H2 & -> & -> & H3 & H4 & H5).
    injection Eh0 as <-.
    apply Hv in H1. apply Hf in H2. apply Ho in H4. apply Ho in H5. rewrite H1, H2, H4, H5.
    destruct (sc_ctor c) as [k|], k' as [k'|]; try contradiction; [|reflexivity].
    apply elab_ctor_correct in H3. now rewrite H3.
Qed.

Lemma elab_contract_correct : forall c c',
  elab_contract c = Some c' <-> elab_contract_rel c c'.
Proof.
  intros c c'. unfold elab_contract, elab_contract_rel.
  destruct (consts_ok c) eqn:Hc; [|split; [discriminate | intros [? _]; discriminate]].
  destruct (prep c) as [c0|] eqn:Ep;
    [|split; [discriminate | intros (_ & c1 & H1 & E1 & _); discriminate]].
  destruct (header c0) as [H|] eqn:Eh;
    [|split; [discriminate | intros (_ & c1 & H1 & E1 & E2 & _); injection E1 as <-; congruence]].
  destruct (forallb (const_ok c c0 H) (sc_vars c)) eqn:Hk.
  - rewrite elab_contract0_correct. split.
    + intro Hr. split; auto. exists c0, H. auto.
    + intros (_ & c1 & H1 & E1 & E2 & _ & Hr). injection E1 as <-. exact Hr.
  - split; [discriminate|]. intros (_ & c1 & H1 & E1 & E2 & E3 & _).
    injection E1 as <-. rewrite Eh in E2. injection E2 as <-. congruence.
Qed.

(** ** Tipagem das expressões elaboradas

    [elab_exp_typed]: a expressão anotada que a elaboração produz tem, pelas
    regras de [Typing.v], o tipo e a mutabilidade que a relação dá a ela. Com
    isso, as anotações (tipo comum, conversões inseridas, tipo dos literais)
    são consistentes com a tipagem da forma anotada. *)

Definition typed_res (C : contract) (u : bool) (G : tenv) (r : eres) (mu : mut) : Prop :=
  match r with
  | RLit _ _ | RStr _ => mu = MPure
  | RExp t e => has_type C u G e t mu
  end.

(** Os bytes de uma string, em base 256, ficam entre [acc · 256^n] e
    [(acc + 1) · 256^n], com [n] o comprimento. *)
Lemma str_key_go_bound : forall s acc, 0 <= acc ->
  acc * 256 ^ str_len s <= str_key_go s acc < (acc + 1) * 256 ^ str_len s.
Proof.
  unfold str_len. induction s as [|c s IH]; intros acc Ha.
  - simpl. lia.
  - cbn [str_key_go String.length]. pose proof (Ascii.N_ascii_bounded c) as Hc.
    assert (Hn : 0 <= Z.of_N (Ascii.N_of_ascii c) < 256) by lia.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    specialize (IH (acc * 256 + Z.of_N (Ascii.N_of_ascii c)) ltac:(lia)).
    assert (Hp : 0 < 256 ^ Z.of_nat (String.length s)) by (apply Z.pow_pos_nonneg; lia).
    nia.
Qed.

Lemma str_word_fits : forall s m, str_len s <= m ->
  fits_uint (8 * m) (str_word s m) = true.
Proof.
  intros s m Hl. unfold str_word. apply fits_uint_spec.
  pose proof (str_key_go_bound s 0 ltac:(lia)) as [H1 H2].
  assert (HL : 0 <= str_len s) by (unfold str_len; lia).
  assert (E : 2 ^ (8 * m) = 256 ^ str_len s * 2 ^ (8 * (m - str_len s))).
  { replace (8 * m) with (8 * str_len s + 8 * (m - str_len s)) by lia.
    rewrite Z.pow_add_r by lia. f_equal. rewrite Z.pow_mul_r by lia. reflexivity. }
  assert (Hp : 0 < 2 ^ (8 * (m - str_len s))) by (apply Z.pow_pos_nonneg; lia).
  rewrite E. nia.
Qed.

Lemma str_lit_typed : forall C u G s t e,
  str_lit s t = Some e -> has_type C u G e t MPure.
Proof.
  intros C u G s t e1 H. destruct t; simpl in H; try discriminate.
  - destruct (wf_vty (TBytes m) && (str_len s <=? m)) eqn:Hc; [|discriminate].
    apply andb_true_iff in Hc as [Hw Hl]. apply Z.leb_le in Hl. injection H as <-.
    constructor; [exact Hw|]. simpl. now apply str_word_fits.
  - destruct (utf8_ok s); [|discriminate]. injection H as <-. constructor; reflexivity.
Qed.

Lemma widths_valid : forall n, In n widths -> valid_width n = true.
Proof.
  unfold widths. simpl. intros n H.
  repeat (destruct H as [<-|H]; [reflexivity|]). contradiction.
Qed.

Lemma mob_lit_ok : forall z t, mob_lit z = Some t ->
  wf_vty t = true /\ fits t z = true /\ is_uint t = (0 <=? z).
Proof.
  unfold mob_lit. intros z t H. destruct (0 <=? z) eqn:Hz.
  - destruct (find (fun n => fits_uint n z) widths) as [n|] eqn:E; [|discriminate].
    simpl in H. some_inv. apply find_some in E as [Hin Hf]. apply widths_valid in Hin.
    refine (conj _ (conj _ _)); [exact Hin | exact Hf | reflexivity].
  - destruct (find (fun n => fits_int n z) widths) as [n|] eqn:E; [|discriminate].
    simpl in H. some_inv. apply find_some in E as [Hin Hf]. apply widths_valid in Hin.
    refine (conj _ (conj _ _)); [exact Hin | exact Hf | reflexivity].
Qed.


Lemma convi_conv_ok : forall t1 t2, t1 <> t2 ->
  wf_vty t1 = true -> convi_ty t1 t2 = true -> conv_ok t1 t2 = true.
Proof.
  intros [] [] Hne Hw H; simpl in *; try reflexivity; try discriminate; try exact H; congruence.
Qed.

Lemma convi_lit_vt : forall z h t,
  wf_vty t = true -> convi_lit z h t = true -> vtype_ok t (VInt z) = true.
Proof.
  intros z h [] Hw H; simpl in *; try discriminate; auto.
  apply orb_true_iff in H as [H|H].
  - apply Z.eqb_eq in H. subst. apply (zero_fits (TBytes m)); auto.
  - destruct h; [|discriminate]. now apply andb_true_iff in H as [_ ?].
Qed.

Lemma coerce_typed : forall C u G r mu t e,
  typed_res C u G r mu -> coerce r t = Some e -> has_type C u G e t mu.
Proof.
  unfold coerce. intros C u G r mu t e Hr H. destruct r as [z h|t1 e1|s]; simpl in Hr.
  - destruct (wf_vty t && convi_lit z h t) eqn:Hc; [|discriminate].
    apply andb_true_iff in Hc as [Hw Hc]. some_inv.
    constructor; auto. eapply convi_lit_vt; eauto.
  - destruct (ty_eqb_spec t1 t) as [->|Hne]; [some_inv; exact Hr|].
    destruct (convi_ty t1 t && wf_vty t1 && wf_vty t) eqn:Hc; [|discriminate].
    apply andb_true_iff in Hc as [Hc Hw]. apply andb_true_iff in Hc as [Hc Hw1]. some_inv.
    constructor; auto. now apply convi_conv_ok.
  - subst mu. eapply str_lit_typed; eauto.
Qed.

Lemma ty_not_mem_self : forall t, t <> TMem t.
Proof. induction t; intro H; try discriminate. injection H as H. auto. Qed.

Lemma coerce_pass_typed : forall C u G r mu t e,
  typed_res C u G r mu -> coerce_pass r t = Some e -> has_type C u G e t mu.
Proof.
  intros C u G r mu t e Hr H. destruct r as [z h|t1 e1|s].
  - exact (coerce_typed C u G (RLit z h) mu t e Hr H).
  - simpl in Hr. unfold coerce_pass in *.
    destruct (ty_eqb_spec (TMem t1) t) as [<-|Hne]; simpl in H.
    + destruct (mem_ok t1) eqn:Hm.
      * some_inv. constructor; auto.
      * exfalso. unfold coerce in H. destruct (ty_eqb_spec t1 (TMem t1)) as [He|];
          [exact (ty_not_mem_self t1 He)|].
        destruct (convi_ty t1 (TMem t1)) eqn:Hc; [|discriminate].
        unfold convi_ty in Hc. destruct t1; simpl in Hc; try discriminate;
          apply (reflect_iff _ _ (ty_eqb_spec _ _)) in Hc; discriminate.
    + exact (coerce_typed C u G (RExp t1 e1) mu t e Hr H).
  - exact (coerce_typed C u G (RStr s) mu t e Hr H).
Qed.

Lemma elab_un_typed : forall C u G op r mu r',
  typed_res C u G r mu -> elab_un u op r = Some r' -> typed_res C u G r' mu.
Proof.
  intros C u G op [z h|t e|s] mu r' Hr H; simpl in *.
  - destruct (lit_un op z); [|discriminate]. now some_inv.
  - destruct (unop_ty op t) as [tr|] eqn:Eu; [|discriminate].
    destruct (wf_vty t) eqn:Hw; [|discriminate]. some_inv. simpl. now constructor.
  - discriminate.
Qed.

Lemma exp_operand_typed : forall C u G r mu t2 e2,
  typed_res C u G r mu -> exp_operand r = Some (t2, e2) ->
  has_type C u G e2 t2 mu /\ wf_vty t2 = true.
Proof.
  intros C u G [z h|t e|s] mu t2 e2 Hr H; simpl in *.
  - destruct (0 <=? z); [|discriminate].
    destruct (mob_lit z) as [t|] eqn:Em; [|discriminate]. some_inv.
    apply mob_lit_ok in Em as (Hw & Hf & _). split; auto.
    constructor; auto. now apply fits_vt.
  - destruct (wf_vty t) eqn:Hw; [|discriminate]. now some_inv.
  - discriminate.
Qed.

Lemma elab_common_typed : forall C u G op r1 r2 mu1 mu2 r,
  typed_res C u G r1 mu1 -> typed_res C u G r2 mu2 ->
  elab_common u op r1 r2 = Some r -> typed_res C u G r (mut_join mu1 mu2).
Proof.
  unfold elab_common. intros C u G op r1 r2 mu1 mu2 r H1 H2 H.
  destruct (ct (cty_of r1) (cty_of r2)) as [t|]; [|discriminate].
  destruct (wf_vty t) eqn:Hw; [|discriminate].
  destruct (lit_left_ok r1 t); [|discriminate]. simpl in H.
  destruct (coerce r1 t) as [e1|] eqn:E1; [|discriminate].
  destruct (coerce r2 t) as [e2|] eqn:E2; [|discriminate].
  destruct (binop_ty op t t) as [tr|] eqn:Eb; [|discriminate]. some_inv. simpl.
  econstructor; eauto using coerce_typed.
Qed.

Lemma elab_based_typed : forall C u G op r1 r2 mu1 mu2 r,
  typed_res C u G r1 mu1 -> typed_res C u G r2 mu2 ->
  elab_based u op r1 r2 = Some r -> typed_res C u G r (mut_join mu1 mu2).
Proof.
  unfold elab_based. intros C u G op r1 r2 mu1 mu2 r H1 H2 H.
  destruct (wf_vty (base (cty_of r1))) eqn:Hw; [|discriminate]. simpl in H.
  destruct (coerce r1 (base (cty_of r1))) as [e1|] eqn:E1; [|discriminate].
  destruct (exp_operand r2) as [[t2 e2]|] eqn:E2; [|discriminate].
  destruct (binop_ty op (base (cty_of r1)) t2) as [tr|] eqn:Eb; [|discriminate].
  some_inv. simpl. eapply exp_operand_typed in E2 as [Ht2 Hw2]; eauto.
  econstructor; eauto using coerce_typed.
Qed.

Lemma elab_bin_typed : forall C u G op r1 r2 mu1 mu2 r,
  typed_res C u G r1 mu1 -> typed_res C u G r2 mu2 ->
  elab_bin u op r1 r2 = Some r -> typed_res C u G r (mut_join mu1 mu2).
Proof.
  intros C u G op r1 r2 mu1 mu2 r H1 H2 H. unfold elab_bin in H.
  destruct r1 as [z1 h1|t1 e1|s1], r2 as [z2 h2|t2 e2|s2];
    try (destruct (is_base_op op); eauto using elab_based_typed, elab_common_typed; fail).
  destruct (is_cmp op); eauto using elab_common_typed.
  destruct (lit_fold op z1 z2); [|discriminate]. some_inv. simpl in *. now subst.
Qed.

Lemma elab_cond_typed : forall C u G r0 r1 r2 mu0 mu1 mu2 r,
  typed_res C u G r0 mu0 -> typed_res C u G r1 mu1 -> typed_res C u G r2 mu2 ->
  elab_cond r0 r1 r2 = Some r -> typed_res C u G r (mut_join (mut_join mu0 mu1) mu2).
Proof.
  unfold elab_cond. intros C u G r0 r1 r2 mu0 mu1 mu2 r H0 H1 H2 H.
  destruct (coerce r0 TBool) as [e0|] eqn:E0; [|discriminate].
  destruct (mob (cty_of r1)) as [m1|]; [|discriminate].
  destruct (mob (cty_of r2)) as [m2|]; [|discriminate].
  destruct (ct (CT m1) (CT m2)) as [t|]; [|discriminate].
  destruct (wf_wty t) eqn:Hw; [|discriminate]. simpl in H.
  destruct (coerce r1 t) as [e1|] eqn:E1; [|discriminate].
  destruct (coerce r2 t) as [e2|] eqn:E2; [|discriminate]. some_inv. simpl.
  constructor; eauto using coerce_typed.
Qed.

Lemma elab_index_typed : forall C u G r1 r2 mu1 mu2 r mu,
  typed_res C u G r1 mu1 -> typed_res C u G r2 mu2 ->
  elab_index r1 r2 (mut_join mu1 mu2) = Some (r, mu) -> typed_res C u G r mu.
Proof.
  intros C u G [z h|[|n|n|m| | | |cd|kt vt|en nn|sn fs|ta an|dt|mt] e1|s1] r2 mu1 mu2 r mu H1 H2 H;
    simpl in *; try discriminate.
  - destruct (coerce r2 (TUint 256)) as [e2|] eqn:E2; [|discriminate].
    destruct (wf_vty (TBytes m) && lit_index_ok m e2) eqn:Ec; [|discriminate].
    apply andb_true_iff in Ec as [Hw Hl]. some_inv. simpl.
    constructor; eauto using coerce_typed.
  - destruct (coerce r2 kt) as [e2|] eqn:E2; [|discriminate]. some_inv. simpl.
    econstructor; eauto using coerce_typed.
  - destruct (coerce r2 (TUint 256)) as [e2|] eqn:E2; [|discriminate].
    destruct (match r2 with RLit z _ => z <? an | _ => true end); [|discriminate].
    some_inv. simpl. eapply (T_ArrIdx _ _ _ _ _ (TArray ta an));
      [reflexivity | exact H1 | eauto using coerce_typed].
  - destruct (coerce r2 (TUint 256)) as [e2|] eqn:E2; [|discriminate]. some_inv. simpl.
    eapply (T_ArrIdx _ _ _ _ _ (TDArray dt)); [reflexivity | exact H1 | eauto using coerce_typed].
  - destruct mt as [| | | | | | | | | |sn fs|ta an|dt|mt']; try discriminate.
    + destruct (coerce r2 (TUint 256)) as [e2|] eqn:E2; [|discriminate].
      destruct (match r2 with RLit z _ => z <? an | _ => true end); [|discriminate].
      some_inv. simpl. eapply (T_ArrIdx _ _ _ _ _ (TMem (TArray ta an)));
        [reflexivity | exact H1 | eauto using coerce_typed].
    + destruct (coerce r2 (TUint 256)) as [e2|] eqn:E2; [|discriminate]. some_inv. simpl.
      eapply (T_ArrIdx _ _ _ _ _ (TMem (TDArray dt)));
        [reflexivity | exact H1 | eauto using coerce_typed].
Qed.

Lemma elab_conv_typed : forall C u G t r mu r',
  typed_res C u G r mu -> elab_conv t r = Some r' -> typed_res C u G r' mu.
Proof.
  unfold elab_conv. intros C u G t r mu r' Hr H.
  destruct (wf_vty t && negb (ty_eqb t TAddrPay)) eqn:Hw0; [|discriminate].
  apply andb_true_iff in Hw0 as [Hw _]. destruct r as [z h|t1 e|s]; simpl in Hr.
  - match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc end;
      [|discriminate].
    some_inv. simpl. constructor; auto.
    apply orb_true_iff in Hc as [Hc|Hc]; [apply orb_true_iff in Hc as [Hc|Hc]|].
    + eapply convi_lit_vt; eauto.
    + apply andb_true_iff in Hc as [Ht Hf]. destruct (ty_eqb_spec t TAddress); [|discriminate].
      subst. exact Hf.
    + destruct t; try discriminate. exact Hc.
  - destruct (conv_ok t1 t && wf_vty t1) eqn:Hc; [|discriminate].
    apply andb_true_iff in Hc as [Hc Hw1]. some_inv. simpl. now constructor.
  - destruct t; try discriminate. cbv beta iota in H.
    destruct (str_lit s (TBytes m)) as [e1|] eqn:Es; [|discriminate].
    injection H as <-. simpl. subst mu. eapply str_lit_typed; eauto.
Qed.

Lemma minmax_fits : forall t, is_int t = true -> wf_ty t = true ->
  fits t (lo t) = true /\ fits t (hi t - 1) = true.
Proof.
  intros t Hi Hw. pose proof (int_num t Hi) as Hn.
  pose proof (hi_pos t Hw Hn). pose proof (lo_nonpos t).
  split; apply fits_range; auto; lia.
Qed.

Lemma int_minmax_typed : forall C u G t,
  is_int t = true -> wf_ty t = true ->
  typed_res C u G (RExp t (ELit t (VInt (lo t)))) MPure /\
  typed_res C u G (RExp t (ELit t (VInt (hi t - 1)))) MPure.
Proof.
  intros C u G t Hi Hw. destruct (minmax_fits t Hi Hw) as [Hlo Hhi].
  assert (Hv : wf_vty t = true).
  { unfold wf_vty. rewrite Hw. destruct t; try discriminate; reflexivity. }
  split; simpl; constructor; auto; now apply fits_vt.
Qed.

Lemma elab_minmax_typed : forall C u G t r,
  (elab_min t = Some r \/ elab_max t = Some r) -> typed_res C u G r MPure.
Proof.
  intros C u G t r H. destruct t eqn:Et;
    try (unfold elab_min, elab_max in H; simpl in H; destruct H as [H|H]; discriminate);
    try (assert (Hi : is_int t = true) by (subst; reflexivity);
         unfold elab_min, elab_max in H; rewrite <- Et in H; rewrite Hi in H; simpl in H;
         destruct (wf_ty t) eqn:Hw; [|destruct H as [H|H]; discriminate];
         destruct (int_minmax_typed C u G t Hi Hw) as [H1 H2];
         destruct H as [H|H]; injection H as <-; assumption).
  unfold elab_min, elab_max in H. rewrite <- Et in H.
  destruct (wf_ty t) eqn:Hw; [|destruct H as [H|H]; subst; discriminate].
  subst. assert (Hv : wf_vty (TEnum e n) = true) by exact Hw.
  simpl in Hw. apply andb_true_iff in Hw as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  destruct H as [H|H]; injection H as <-; simpl;
    (apply T_Lit; [exact Hv | cbn [vtype_ok fits]; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt;
                              lia]).
Qed.

Lemma index_of_lt : forall x l j, index_of x l = Some j -> (j < List.length l)%nat.
Proof.
  intros x l. induction l as [|y l IH]; intros j H; simpl in H; [discriminate|].
  destruct (String.eqb x y); [injection H as <-; simpl; lia|].
  destruct (index_of x l) as [j'|] eqn:E; [|discriminate]. injection H as <-.
  specialize (IH j' eq_refl). simpl. lia.
Qed.

Lemma elab_enum_typed : forall C u G D en v r,
  elab_enum D en v = Some r -> typed_res C u G r MPure.
Proof.
  unfold elab_enum. intros C u G D en v r H.
  destruct (find_enum D en) as [ed|]; [|discriminate].
  destruct (index_of v (en_members ed)) as [j|] eqn:Ej; [|discriminate].
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hw end; [|discriminate].
  injection H as <-. simpl. apply T_Lit; [exact Hw|].
  apply index_of_lt in Ej. cbn [vtype_ok fits]. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt.
  lia.
Qed.

Lemma elab_payable_typed : forall C u G r mu r',
  typed_res C u G r mu -> elab_payable r = Some r' -> typed_res C u G r' mu.
Proof.
  intros C u G [z h|t e|s] mu r' Hr H; simpl in *; [| |discriminate].
  - destruct (z =? 0); [|discriminate]. injection H as <-. subst. simpl.
    apply T_Lit; reflexivity.
  - destruct t; try discriminate; injection H as <-; simpl; [|exact Hr].
    apply T_Conv; auto.
Qed.

Lemma karg_typed : forall C u G p r mu t e,
  typed_res C u G r mu -> karg p r = Some (t, e) -> has_type C u G e t mu /\ wf_wty t = true.
Proof.
  intros C u G p [z h|t0 e0|s] mu t e Hr H; unfold karg in H.
  - destruct p; [discriminate|].
    destruct (mob_lit z) as [t1|] eqn:Em; [|discriminate].
    destruct (coerce (RLit z h) t1) as [e1|] eqn:Ec; [|discriminate]. injection H as <- <-.
    split; [eapply coerce_typed; eauto|].
    apply mob_lit_ok in Em as (Hw & _ & _). unfold wf_wty. unfold wf_vty in Hw.
    apply andb_true_iff in Hw as [Hv Hw]. rewrite Hw, andb_true_r. unfold is_word. rewrite Hv.
    destruct (z <? 0); destruct t1; try discriminate; reflexivity.
  - destruct (wf_wty t0) eqn:Hw; [|discriminate]. injection H as <- <-.
    split; [exact Hr | exact Hw].
  - discriminate.
Qed.

Theorem elab_typed_mut : forall D C u G,
  (forall e r mu, elab_e D C u G e r mu -> typed_res C u G r mu) /\
  (forall es ts es' mu, elab_as D C u G es ts es' mu -> args_typed C u G es' ts mu) /\
  (forall p es ts es' mu, elab_ks D C u G p es ts es' mu ->
     args_typed C u G es' ts mu /\ forallb wf_wty ts = true).
Proof.
  intros D C u G. apply elab_mutind; intros; simpl.
  - now constructor.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - now constructor.
  - now constructor.
  - constructor.
  - eauto using elab_un_typed.
  - eauto using elab_bin_typed.
  - constructor; eauto using coerce_typed.
  - constructor; eauto using coerce_typed.
  - eauto using elab_cond_typed.
  - eauto using elab_index_typed.
  - eauto using elab_conv_typed.
  - eauto using elab_minmax_typed.
  - eauto using elab_minmax_typed.
  - simpl in H. eapply T_Field; eauto.
  - eapply elab_enum_typed; eauto.
  - simpl in H. eapply T_Length; eauto.
  - simpl in H. eapply T_Field; eauto.
  - (* EL_LengthBytes: [(b == 0) ? M : M] *)
    simpl in H. unfold bytes_len.
    match goal with Hv : valid_bytes ?m = true |- _ =>
      unfold valid_bytes in Hv; apply andb_true_iff in Hv as [Hv1 Hv2];
      apply Z.leb_le in Hv1; apply Z.leb_le in Hv2 end.
    assert (Hw : wf_vty (TBytes m) = true)
      by (unfold wf_vty; simpl; unfold valid_bytes; rewrite andb_true_iff, !Z.leb_le; lia).
    replace mu with (mut_join (mut_join (mut_join mu MPure) MPure) MPure) by (destruct mu; reflexivity).
    apply T_Cond; [reflexivity | | |].
    + apply T_Bin with (t2 := TBytes m); [| exact Hw | exact Hw | exact H |].
      * simpl. rewrite Z.eqb_refl. reflexivity.
      * apply T_Lit; [exact Hw|]. cbn [vtype_ok fits bits]. unfold fits_uint.
        rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. split; [lia|]. apply Z.pow_pos_nonneg; lia.
    + apply T_Lit; [reflexivity|]. simpl. unfold fits_uint.
      rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. split; [lia|]. simpl. lia.
    + apply T_Lit; [reflexivity|]. simpl. unfold fits_uint.
      rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. split; [lia|]. simpl. lia.
  - econstructor; eauto.
  - constructor; auto.
  - constructor; auto. eapply coerce_typed; eauto.
  - eapply coerce_typed; eauto.
  - eauto using elab_payable_typed.
  - apply T_Balance. eapply coerce_typed; eauto.
  - simpl in H. eapply T_Field; eauto.
  - apply T_Conv; try reflexivity. apply (T_Env C u G EvThis).
  - subst rs. match goal with Hk : ext_ok _ _ _ _ = true |- _ =>
      unfold ext_ok in Hk; apply andb_true_iff in Hk as [Hp Hr] end.
    eapply T_Ext; [| exact Hp | exact Hr | left; reflexivity | reflexivity].
    constructor; [exact H|]. constructor; [apply T_Lit; reflexivity | assumption].
  - subst rs. match goal with Hk : ext_ok _ _ _ _ = true |- _ =>
      unfold ext_ok in Hk; apply andb_true_iff in Hk as [Hp Hr] end.
    eapply T_Ext; [| exact Hp | exact Hr | right; reflexivity | reflexivity].
    constructor; [exact H|]. constructor; [eapply coerce_typed; eauto | assumption].
  - destruct H as [Ha Hw]. now apply T_Keccak.
  - constructor.
  - constructor; [eapply coerce_pass_typed; eauto | auto].
  - split; [constructor | reflexivity].
  - match goal with
    | Hr : typed_res _ _ _ ?r _, Hk : karg _ ?r = Some _, Hs : args_typed _ _ _ _ _ _ /\ _ |- _ =>
        destruct Hs as [Ha Hw]; destruct (karg_typed _ _ _ _ _ _ _ _ Hr Hk) as [Ht Hwt]
    end.
    split; [constructor; assumption | simpl; rewrite Hwt; exact Hw].
Qed.

Theorem elab_exp_typed : forall D C u G e t e' mu,
  elab_e D C u G e (RExp t e') mu -> has_type C u G e' t mu.
Proof. intros D C u G e t e' mu H. exact (proj1 (elab_typed_mut D C u G) _ _ _ H). Qed.

(** ** Fidelidade do cálculo das expressões literais

    Nas fórmulas da especificação, [z1 ** z2 = z1^z2], [z1 << z2 = z1 · 2^z2] e
    [z1 >> z2 = ⌊z1 / 2^z2⌋], com [z2 >= 0]; o resultado precisa satisfazer
    R-LITERAL. *)

Definition lit_bin_spec (op : binop) (z1 z2 : Z) : option Z :=
  match op with
  | BExp => if z2 <? 0 then None else Some (z1 ^ z2)
  | BShl => if z2 <? 0 then None else Some (z1 * 2 ^ z2)
  | BShr => if z2 <? 0 then None else Some (z1 / 2 ^ z2)
  | _ => lit_bin op z1 z2
  end.

Lemma not_lit_ok : forall z, 2 ^ 512 <= Z.abs z -> bounded (Some z) = None.
Proof.
  intros z H. simpl. unfold lit_ok.
  destruct (Z.abs z <? 2 ^ 512) eqn:E; [apply Z.ltb_lt in E; lia | reflexivity].
Qed.

Theorem lit_fold_spec : forall op z1 z2,
  lit_ok z1 = true -> lit_fold op z1 z2 = bounded (lit_bin_spec op z1 z2).
Proof.
  intros op z1 z2 Hz. unfold lit_ok in Hz. apply Z.ltb_lt in Hz.
  unfold lit_fold. destruct op; try reflexivity; simpl.
  - (* ** *)
    destruct (z2 <? 0) eqn:Hn; [reflexivity|]. apply Z.ltb_ge in Hn.
    destruct (z2 <=? 512) eqn:Hs; [reflexivity|]. apply Z.leb_gt in Hs.
    destruct (Z.abs z1 <=? 1) eqn:Ha.
    + apply Z.leb_le in Ha.
      assert (Hc : z1 = -1 \/ z1 = 0 \/ z1 = 1) by lia.
      destruct Hc as [-> | [-> | ->]].
      * rewrite pow_m1_l by lia. now destruct (Z.even z2).
      * rewrite Z.pow_0_l by lia. now destruct (Z.even z2).
      * rewrite Z.pow_1_l by lia. now destruct (Z.even z2).
    + apply Z.leb_gt in Ha. symmetry. apply not_lit_ok. rewrite Z.abs_pow.
      apply Z.le_trans with (2 ^ z2).
      * apply Z.pow_le_mono_r; lia.
      * apply Z.pow_le_mono_l; lia.
  - (* << *)
    destruct (z2 <? 0) eqn:Hn; [reflexivity|]. apply Z.ltb_ge in Hn.
    destruct (z1 =? 0) eqn:H0; [apply Z.eqb_eq in H0; now subst|].
    apply Z.eqb_neq in H0.
    destruct (z2 <? 512) eqn:Hs; [reflexivity|]. apply Z.ltb_ge in Hs.
    symmetry. apply not_lit_ok. rewrite Z.abs_mul, (Z.abs_eq (2 ^ z2)) by lia.
    assert (2 ^ 512 <= 2 ^ z2) by (apply Z.pow_le_mono_r; lia). nia.
  - (* >> *)
    destruct (z2 <? 0) eqn:Hn; [reflexivity|]. apply Z.ltb_ge in Hn.
    destruct (z2 <? 512) eqn:Hs; [reflexivity|]. apply Z.ltb_ge in Hs.
    assert (Hp : 2 ^ 512 <= 2 ^ z2) by (apply Z.pow_le_mono_r; lia).
    replace (z1 / 2 ^ z2) with (if z1 <? 0 then -1 else 0); [reflexivity|].
    destruct (z1 <? 0) eqn:Hs1.
    + apply Z.ltb_lt in Hs1. apply Z.div_unique with (z1 + 2 ^ z2); lia.
    + apply Z.ltb_ge in Hs1. symmetry. apply Z.div_small. lia.
Qed.

End Elaboration.

(** ** Programas (ADR 0018)

    A interface externa de cada contrato é a do seu cabeçalho depois de
    [prep]: as funções [public]/[external] (inclusive os getters das
    constantes públicas) e os getters das variáveis [public], que são [view]
    e devolvem os componentes em memória. A de uma interface são as suas
    assinaturas. Os tipos são resolvidos com os nomes dos contratos e
    interfaces do programa. *)

Definition ext_sigs (H : contract) : list xsig :=
  map (fun fd => (fd_name fd, (map snd (fd_params fd), map snd (fd_rets fd), fd_mut fd)))
      (filter (fun fd => is_external (fd_vis fd)) (c_funs H))
  ++ flat_map (fun vd => match vd_vis vd with
                         | Public =>
                             let gs := getter_sig (vd_type vd) in
                             [(vd_name vd, (fst gs, map mem_of (snd gs), View))]
                         | _ => []
                         end) (c_vars H).

(** ** Declarações de nível de arquivo e nomes qualificados (F13c, ADR 0033)

    Antes da elaboração, cada contrato recebe as declarações que vê, com
    nomes canônicos, e fica autocontido ([scope_c]):
    - as structs e enums do próprio contrato [C] passam a se chamar [C.S],
      e os usos sem qualificação no contrato também. Assim um tipo tem o
      mesmo nome anotado em todo o programa: [D.S] em [C] é o mesmo tipo que
      [S] em [D];
    - as structs, enums, eventos e erros de nível de arquivo entram com o
      nome simples, e os dos outros contratos e interfaces com o nome
      qualificado [D.N];
    - os eventos e erros do próprio contrato ficam com o nome simples, e um
      uso qualificado [C.E] passa ao nome simples: eles não são tipos, e a
      assinatura ABI usa o nome simples ([base_name]).

    Um nome qualificado que não denota uma declaração do contrato ou da
    interface não é declarado no contrato, e a elaboração o rejeita. *)

Definition qual (d x : ident) : ident := String.append d (String.append "." x).

(** ** Tamanhos de array dados por constantes (F13d, ADR 0034)

    [scope_c] também avalia os tamanhos [SyArrayC t l]: as constantes do
    contrato são substituídas e a expressão é avaliada como as partes de uma
    divisão ([seval], R-CONST-EVAL). O tamanho é inteiro, de 1 a
    [2^256 - 1]. Uma conversão, um [?:] ou um nome que não é constante não
    tem valor nessa avaliação, e um resultado intermediário que não cabe no
    seu tipo é um erro, como no solc ([type/array-length-*]). Um tamanho sem
    valor fica como [SyArrayC], que [resolve] rejeita. *)
Fixpoint slen_e (l : slen) : sexpr :=
  match l with
  | LNum z => SxNum z
  | LHex z d => SxHex z d
  | LName x => SxName x
  | LUn op l1 => SxUn op (slen_e l1)
  | LBin op l1 l2 => SxBin op (slen_e l1) (slen_e l2)
  end.

Definition len_in (ds : list (ident * (sty * sexpr))) (l : slen) : option Z :=
  match inline_e (S (List.length ds)) ds (slen_e l) with
  | Some e => match seval e with CVal z _ => if len_ok z then Some z else None | _ => None end
  | None => None
  end.

Section Qualify.
Variable r : ident -> ident.     (** structs e enums *)
Variable re : ident -> ident.    (** eventos e erros *)
Variable rl : slen -> option Z.  (** tamanhos de array *)

Fixpoint q_ty (t : sty) : sty :=
  match t with
  | SyMapping k v => SyMapping (q_ty k) (q_ty v)
  | SyNamed x => SyNamed (r x)
  | SyArray t1 n => SyArray (q_ty t1) n
  | SyArrayC t1 l => match rl l with Some n => SyArray (q_ty t1) n | None => SyArrayC (q_ty t1) l end
  | SyDArray t1 => SyDArray (q_ty t1)
  | SyMem t1 => SyMem (q_ty t1)
  | _ => t
  end.

Fixpoint q_e (e : sexpr) : sexpr :=
  match e with
  | SxBool _ | SxNum _ | SxHex _ _ | SxName _ | SxEnv _ | SxThis | SxStr _ => e
  | SxUn op e1 => SxUn op (q_e e1)
  | SxBin op e1 e2 => SxBin op (q_e e1) (q_e e2)
  | SxAnd e1 e2 => SxAnd (q_e e1) (q_e e2)
  | SxOr e1 e2 => SxOr (q_e e1) (q_e e2)
  | SxCond e0 e1 e2 => SxCond (q_e e0) (q_e e1) (q_e e2)
  | SxIndex e1 e2 => SxIndex (q_e e1) (q_e e2)
  | SxConv t e1 => SxConv (q_ty t) (q_e e1)
  | SxMin t => SxMin (q_ty t)
  | SxMax t => SxMax (q_ty t)
  | SxField e1 fl => SxField (q_e e1) fl
  | SxEnumVal en v => SxEnumVal (r en) v
  | SxLength e1 => SxLength (q_e e1)
  | SxCall f args => SxCall (r f) (map q_e args)
  | SxNew t e1 => SxNew (q_ty t) (q_e e1)
  | SxConst x t e1 => SxConst x (q_ty t) (q_e e1)
  | SxPayable e1 => SxPayable (q_e e1)
  | SxBalance e1 => SxBalance (q_e e1)
  | SxExt e0 f ev args => SxExt (q_e e0) f (option_map q_e ev) (map q_e args)
  | SxKeccak p args => SxKeccak p (map q_e args)
  end.

Definition q_t (src : stup) : stup :=
  match src with TuCall e => TuCall (q_e e) | TuList es => TuList (map q_e es) end.

Definition q_p (p : ident * sty) : ident * sty := (fst p, q_ty (snd p)).

Fixpoint q_s (s : sstmt) : sstmt :=
  match s with
  | SsDecl t x i => SsDecl (q_ty t) x (option_map q_e i)
  | SsAssign lv e => SsAssign (q_e lv) (q_e e)
  | SsOpAssign op lv e => SsOpAssign op (q_e lv) (q_e e)
  | SsCall f args => SsCall f (map q_e args)
  | SsBlock ss => SsBlock (map q_s ss)
  | SsUnchecked ss => SsUnchecked (map q_s ss)
  | SsIf e s1 s2 => SsIf (q_e e) (q_s s1) (q_s s2)
  | SsWhile e s1 => SsWhile (q_e e) (q_s s1)
  | SsBreak | SsContinue | SsPlaceholder => s
  | SsRevert m => SsRevert (option_map q_e m)
  | SsReturn o => SsReturn (option_map q_e o)
  | SsRequire e m => SsRequire (q_e e) (option_map q_e m)
  | SsAssert e => SsAssert (q_e e)
  | SsDelete lv => SsDelete (q_e lv)
  | SsPush lv o => SsPush (q_e lv) (option_map q_e o)
  | SsPop lv => SsPop (q_e lv)
  | SsEmit ev args => SsEmit (re ev) (map q_e args)
  | SsRevertErr er args => SsRevertErr (re er) (map q_e args)
  | SsRequireErr e er args => SsRequireErr (q_e e) (re er) (map q_e args)
  | SsMod ps args body => SsMod (map q_p ps) (map q_e args) (map q_s body)
  | SsPlace ss => SsPlace (map q_s ss)
  | SsExt e0 f ev args => SsExt (q_e e0) f (option_map q_e ev) (map q_e args)
  | SsLow kt ea ev => SsLow kt (q_e ea) (option_map q_e ev)
  | SsTry e0 f ev args rets body cerr cpanic call =>
      SsTry (q_e e0) f (option_map q_e ev) (map q_e args)
        (map (fun p => (fst p, q_ty (snd p))) rets) (map q_s body)
        (option_map (fun p => (fst p, map q_s (snd p))) cerr)
        (option_map (fun p => (fst p, map q_s (snd p))) cpanic)
        (option_map (map q_s) call)
  | SsDeclTup ds src => SsDeclTup (map (option_map q_p) ds) (q_t src)
  | SsAssignTup xs src => SsAssignTup xs (q_t src)
  | SsReturnTup es => SsReturnTup (map q_e es)
  end.

Definition q_fun (f : sfun_decl) : sfun_decl :=
  mkSFun (sf_name f) (map q_p (sf_params f)) (map q_p (sf_rets f)) (sf_vis f) (sf_mut f)
    (map q_s (sf_body f)) (map (fun m => (fst m, map q_e (snd m))) (sf_mods f)).

Definition q_struct (n : ident -> ident) (d : sstruct_decl) : sstruct_decl :=
  mkSStruct (n (st_name d)) (map q_p (st_fields d)).

Definition q_event (n : ident -> ident) (d : sevent_decl) : sevent_decl :=
  mkSEvent (n (sev_name d)) (map (fun p => (q_ty (fst p), snd p)) (sev_params d)).

Definition q_error (n : ident -> ident) (d : serror_decl) : serror_decl :=
  mkSError (n (ser_name d)) (map q_ty (ser_params d)).

End Qualify.

(** Os renomeadores do contrato [c]: [S ↦ c.S] para as suas structs e
    enums, e [c.E ↦ E] para os seus eventos e erros. *)
Definition own_ty (c : scontract) (x : ident) : ident :=
  if existsb (String.eqb x) (type_names c) then qual (sc_name c) x else x.

Definition own_ev (c : scontract) (x : ident) : ident :=
  match find (fun y => String.eqb x (qual (sc_name c) y))
             (map sev_name (sc_events c) ++ map ser_name (sc_errors c)) with
  | Some y => y
  | None => x
  end.

(** Os tamanhos de array com as constantes do contrato [c]; no nível do
    arquivo, só literais e operadores. *)
Definition len_of (c : scontract) : slen -> option Z := len_in (cdefs c).

Definition file_len : slen -> option Z := len_in [].

(** As declarações do contrato ou interface [d] vistas de outro contrato. *)
Definition foreign_structs (d : scontract) : list sstruct_decl :=
  map (q_struct (own_ty d) (len_of d) (qual (sc_name d))) (sc_structs d).

Definition foreign_enums (d : scontract) : list senum_decl :=
  map (fun e => mkSEnum (qual (sc_name d) (en_name e)) (en_members e)) (sc_enums d).

Definition foreign_events (d : scontract) : list sevent_decl :=
  map (q_event (own_ty d) (len_of d) (qual (sc_name d))) (sc_events d).

Definition foreign_errors (d : scontract) : list serror_decl :=
  map (q_error (own_ty d) (len_of d) (qual (sc_name d))) (sc_errors d).

Definition others (P : sprogram) (c : scontract) : list scontract :=
  filter (fun d => negb (String.eqb (sc_name d) (sc_name c))) (sp_contracts P).

Definition idn (x : ident) : ident := x.

Definition scope_c (P : sprogram) (c : scontract) : scontract :=
  let r := own_ty c in
  let re := own_ev c in
  let rl := len_of c in
  let os := others P c in
  mkSContract (sc_name c)
    (map (q_struct r rl r) (sc_structs c) ++ map (q_struct idn file_len idn) (sp_structs P)
       ++ flat_map foreign_structs os)
    (map (fun e => mkSEnum (r (en_name e)) (en_members e)) (sc_enums c) ++ sp_enums P
       ++ flat_map foreign_enums os)
    (map (fun v => mkSVar (sv_name v) (q_ty r rl (sv_type v)) (sv_vis v)
                          (option_map (q_e r rl) (sv_init v)) (sv_kind v)) (sc_vars c))
    (map (q_fun r re rl) (sc_funs c))
    (option_map (fun k => mkSCtor (map (q_p r rl) (sk_params k)) (map (q_s r re rl) (sk_body k))
                            (map (fun m => (fst m, map (q_e r rl) (snd m))) (sk_mods k))
                            (sk_payable k)) (sc_ctor c))
    (map (q_event r rl idn) (sc_events c) ++ map (q_event idn file_len idn) (sp_events P)
       ++ flat_map foreign_events os)
    (map (q_error r rl idn) (sc_errors c) ++ map (q_error idn file_len idn) (sp_errors P)
       ++ flat_map foreign_errors os)
    (map (fun m => mkSMod (smd_name m) (map (q_p r rl) (smd_params m)) (map (q_s r re rl) (smd_body m)))
         (sc_mods c))
    (sc_iface c) (option_map (q_fun r re rl) (sc_receive c)) (option_map (q_fun r re rl) (sc_fallback c)).

Definition names0 (P : sprogram) : xtable := map (fun c => (sc_name c, [])) (sp_contracts P).

Definition sigs_of (P : sprogram) (c : scontract) : list xsig :=
  match prep (scope_c P c) with
  | Some c0 => match header (names0 P) c0 with Some H => ext_sigs H | None => [] end
  | None => []
  end.

Definition xtable_of (P : sprogram) : xtable :=
  map (fun c => (sc_name c, sigs_of P c)) (sp_contracts P).

(** F-Interface: assinaturas de funções [external], sem corpo e sem
    modificadores, com parâmetros e retornos admissíveis em memória (desde a
    F13b, qualquer número de retornos), e declarações de structs, enums,
    eventos e erros (F13c); nomes distintos, campos e membros distintos.
    Nada mais: variáveis, construtor, modificadores, [receive], [fallback]. *)
Definition iface_ok (P : sprogram) (c : scontract) : bool :=
  match sc_vars c, sc_ctor c, sc_mods c, sc_receive c, sc_fallback c with
  | [], None, [], None, None =>
      nodupb (type_names c ++ map sf_name (sc_funs c) ++ map sev_name (sc_events c)
              ++ map ser_name (sc_errors c))
      && forallb (fun d => nodupb (map fst (st_fields d))) (sc_structs c)
      && forallb (fun d => nodupb (en_members d)) (sc_enums c)
      && forallb (fun f => ext_only (sf_vis f)
                           && match sf_body f with [] => true | _ => false end
                           && match sf_mods f with [] => true | _ => false end) (sc_funs c)
      && match header (xtable_of P) (scope_c P c) with
         | Some H => forallb (fun fd => forallb (fun p => decl0_ok (snd p)) (fd_params fd ++ fd_rets fd))
                       (c_funs H)
         | None => false
         end
  | _, _, _, _, _ => false
  end.

Definition is_contract (c : scontract) : bool := negb (sc_iface c).

Definition decl_member_names (c : scontract) : list ident :=
  type_names c ++ map sv_name (sc_vars c) ++ map sf_name (sc_funs c)
  ++ map sev_name (sc_events c) ++ map ser_name (sc_errors c) ++ map smd_name (sc_mods c).

Definition file_names (P : sprogram) : list ident :=
  map st_name (sp_structs P) ++ map en_name (sp_enums P) ++ map sev_name (sp_events P)
  ++ map ser_name (sp_errors P).

Definition fresh_in (ls : list ident) (x : ident) : bool := negb (existsb (String.eqb x) ls).

(** F-Programa: nomes de nível de arquivo (contratos, interfaces, structs,
    enums, eventos e erros) distintos, interfaces bem formadas, nenhum
    membro de contrato com o nome de uma interface, nenhum membro com o nome
    de uma declaração de nível de arquivo (R-SHADOW) e, em cada contrato, as
    declarações de tipos conferidas antes da qualificação ([tdecls_ok]: uma
    local com o nome de uma struct do contrato é R-SHADOW). *)
Definition prog_ok (P : sprogram) : bool :=
  let cs := sp_contracts P in
  let inames := map sc_name (filter sc_iface cs) in
  nodupb (map sc_name cs ++ file_names P) && forallb (iface_ok P) (filter sc_iface cs)
  && forallb (fun c => forallb (fresh_in inames) (decl_member_names c)) (filter is_contract cs)
  && forallb (fun c => forallb (fresh_in (file_names P)) (decl_member_names c)) cs
  && forallb tdecls_ok (filter is_contract cs).

(** Os contratos elaborados: os contratos do programa depois de [scope_c]. *)
Definition scoped (P : sprogram) : list scontract :=
  map (scope_c P) (filter is_contract (sp_contracts P)).

Definition elab_prog (P : sprogram) (P' : program) : Prop :=
  prog_ok P = true /\ Forall2 (elab_contract_rel (xtable_of P)) (scoped P) P'.

(** Tipagem da forma concreta: o programa se elabora, e a elaboração é bem
    tipada. *)
Definition concrete_wt (P : sprogram) : Prop := exists P', elab_prog P P' /\ wt_program P'.

Definition elab_program (P : sprogram) : option program :=
  if prog_ok P then map_opt (elab_contract (xtable_of P)) (scoped P) else None.

(** A elaboração extraída: o programa anotado, se o programa concreto é bem
    tipado. As interfaces não aparecem no programa anotado: as chamadas
    trazem as assinaturas. *)
Definition elaborate (P : sprogram) : option program :=
  match elab_program P with
  | Some P' => if typecheck P' then Some P' else None
  | None => None
  end.

Ltac some_inv :=
  repeat match goal with
  | H : Some _ = Some _ |- _ => injection H as; subst
  | H : (_, _) = (_, _) |- _ => injection H as; subst
  end.

Theorem elab_program_correct : forall P P', elab_program P = Some P' <-> elab_prog P P'.
Proof.
  intros P P'. unfold elab_program, elab_prog. destruct (prog_ok P).
  - rewrite (map_opt_correct _ _ (elab_contract_correct (xtable_of P))). intuition.
  - split; [discriminate | intros [H _]; discriminate].
Qed.

(** ** Teoremas principais *)

Theorem elab_sound : forall P P',
  elaborate P = Some P' -> elab_prog P P' /\ typecheck P' = true.
Proof.
  unfold elaborate. intros P P' H.
  destruct (elab_program P) as [P0|] eqn:E; [|discriminate].
  destruct (typecheck P0) eqn:Et; [|discriminate]. some_inv.
  split; auto. now apply elab_program_correct.
Qed.

Corollary elab_sound_wt : forall P P', elaborate P = Some P' -> wt_program P'.
Proof. intros P P' H. apply typecheck_correct. exact (proj2 (elab_sound P P' H)). Qed.

Theorem elab_complete : forall P P',
  elab_prog P P' -> wt_program P' -> elaborate P = Some P'.
Proof.
  unfold elaborate. intros P P' H1 H2.
  apply elab_program_correct in H1. apply typecheck_correct in H2. now rewrite H1, H2.
Qed.

Corollary elaborate_iff : forall P, (exists P', elaborate P = Some P') <-> concrete_wt P.
Proof.
  intro P. split.
  - intros (P' & H). exists P'. split; [exact (proj1 (elab_sound P P' H)) | exact (elab_sound_wt P P' H)].
  - intros (P' & H1 & H2). exists P'. now apply elab_complete.
Qed.

