(** * Values — tipos bem formados, valores, operadores e conversões

    Seções "Tipos" (faixas, operadores, conversões explícitas), "Valores" e
    "Operações auxiliares" (aritmética e conversões) da especificação, no
    fragmento do M1 mais o primeiro incremento da F3b (ADR 0009): [intN],
    [bytesM], todos os operadores sobre tipos valor e as conversões entre
    inteiros, [bytesM] e [address].

    As definições executáveis ficam eficientes para o interpretador extraído
    (deslocamentos e potências não calculam [2^z] para [z] grande), e os
    lemas [*_spec] provam que elas coincidem com as fórmulas da
    especificação. *)

From Stdlib Require Import ZArith String List Bool Lia Zpow_facts.
From SolPbt Require Import Syntax.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Tipos *)

Definition valid_width (n : Z) : bool :=
  (8 <=? n) && (n <=? 256) && (n mod 8 =? 0).

Definition valid_bytes (m : Z) : bool := (1 <=? m) && (m <=? 32).

(** Na forma anotada, [string] é um tipo valor (ADR 0031): o valor é a
    sequência de bytes, imutável, e não há referência nem caminho para ela. *)
Definition is_value_type (t : ty) : bool :=
  match t with
  | TMapping _ _ | TStruct _ _ | TArray _ _ | TDArray _ | TMem _ => false
  | _ => true
  end.

Definition is_string (t : ty) : bool := match t with TString => true | _ => false end.

(** Os tipos valor do Solidity: os tipos valor da forma anotada, exceto
    [string]. São os que [==], o condicional (R-TERNARY-REF), [keccak256]
    (R-KECCAK-VALUE) e [immutable] aceitam, e os que ocupam uma palavra na
    ABI. *)
Definition is_word (t : ty) : bool := is_value_type t && negb (is_string t).

(** O tipo de um componente de um objeto em memória cujo tipo em storage é
    [t]: o próprio [t] para tipos valor, e uma referência de memória para
    tipos referência. *)
Definition mem_of (t : ty) : ty := if is_value_type t then t else TMem t.

(** Tipos bem formados: larguras válidas, chaves de mapeamento de tipo valor,
    enums com 1 a 256 membros, structs com ao menos um campo e arrays fixos
    com ao menos um elemento (seção "Boa formação"). [wf_ty] é a boa formação
    dos tipos de storage, sem [TMem]; os tipos em memória das locais estão em
    [Typing.v]. *)
Fixpoint wf_ty (t : ty) : bool :=
  match t with
  | TBool | TAddress | TAddrPay | TContract _ | TString => true
  | TUint n | TInt n => valid_width n
  | TBytes m => valid_bytes m
  | TMapping k v => is_value_type k && wf_ty k && wf_ty v
  | TEnum _ n => (1 <=? n) && (n <=? 256)
  | TStruct _ fs =>
      negb (List.length fs =? 0)%nat &&
      (fix go (l : list ty) : bool :=
         match l with [] => true | t1 :: l' => wf_ty t1 && go l' end) fs
  | TArray t1 n => (1 <=? n) && (n <? 2 ^ 256) && wf_ty t1
  | TDArray t1 => wf_ty t1
  | TMem _ => false
  end.

Definition wf_vty (t : ty) : bool := is_value_type t && wf_ty t.

Definition wf_wty (t : ty) : bool := is_word t && wf_ty t.

Fixpoint ty_eqb (t1 t2 : ty) : bool :=
  match t1, t2 with
  | TBool, TBool | TAddress, TAddress | TAddrPay, TAddrPay | TString, TString => true
  | TContract d1, TContract d2 => String.eqb d1 d2
  | TUint n1, TUint n2 | TInt n1, TInt n2 | TBytes n1, TBytes n2 => Z.eqb n1 n2
  | TMapping k1 v1, TMapping k2 v2 => ty_eqb k1 k2 && ty_eqb v1 v2
  | TEnum e1 n1, TEnum e2 n2 => String.eqb e1 e2 && Z.eqb n1 n2
  | TStruct s1 fs1, TStruct s2 fs2 =>
      String.eqb s1 s2 &&
      (fix go (l1 l2 : list ty) : bool :=
         match l1, l2 with
         | [], [] => true
         | a1 :: l1', a2 :: l2' => ty_eqb a1 a2 && go l1' l2'
         | _, _ => false
         end) fs1 fs2
  | TArray a1 n1, TArray a2 n2 => ty_eqb a1 a2 && Z.eqb n1 n2
  | TDArray a1, TDArray a2 | TMem a1, TMem a2 => ty_eqb a1 a2
  | _, _ => false
  end.

Lemma ty_eqb_iff : forall t1 t2, ty_eqb t1 t2 = true <-> t1 = t2.
Proof.
  induction t1 using ty_ind'; destruct t2; simpl;
    try (split; [discriminate | congruence]); try (split; reflexivity);
    try (rewrite Z.eqb_eq; split; congruence);
    try (rewrite String.eqb_eq; split; congruence).
  - rewrite andb_true_iff, IHt1_1, IHt1_2. split; [intros [-> ->] | intro H; inversion H];
      auto.
  - rewrite andb_true_iff, String.eqb_eq, Z.eqb_eq. split; [intros [-> ->] | intro H;
      inversion H]; auto.
  - rewrite andb_true_iff, String.eqb_eq.
    assert (Hl : forall l2,
      (fix go (l1 l2 : list ty) : bool :=
          match l1, l2 with
          | [], [] => true
          | a1 :: l1', a2 :: l2' => ty_eqb a1 a2 && go l1' l2'
          | _, _ => false
          end) fs l2 = true <-> fs = l2).
    { induction H as [|a fs' Ha Hfs IH]; intros [|b l2];
        try (split; [discriminate | congruence]); [split; reflexivity|].
      rewrite andb_true_iff, Ha, IH. split; [intros [-> ->] | intro E; inversion E]; auto. }
    rewrite Hl. split; [intros [-> ->] | intro E; inversion E]; auto.
  - rewrite andb_true_iff, IHt1, Z.eqb_eq. split; [intros [-> ->] | intro E; inversion E];
      auto.
  - rewrite IHt1. split; [intros -> | intro E; inversion E]; auto.
  - rewrite IHt1. split; [intros -> | intro E; inversion E]; auto.
Qed.

Lemma ty_eqb_spec : forall t1 t2, reflect (t1 = t2) (ty_eqb t1 t2).
Proof. intros. apply iff_reflect. symmetry. apply ty_eqb_iff. Qed.

Lemma ty_eqb_refl : forall t, ty_eqb t t = true.
Proof. intro t. destruct (ty_eqb_spec t t); congruence. Qed.

(** Classes de tipos: $\mathcal{I}$ (inteiros), $\mathcal{I}_u$, $\mathcal{B}$ e os tipos
    ordenados (comparáveis com [<]). *)
Definition is_int (t : ty) : bool :=
  match t with TUint _ | TInt _ => true | _ => false end.

Definition is_uint (t : ty) : bool :=
  match t with TUint _ => true | _ => false end.

Definition is_signed (t : ty) : bool :=
  match t with TInt _ => true | _ => false end.

Definition is_bytes (t : ty) : bool :=
  match t with TBytes _ => true | _ => false end.

Definition is_ordered (t : ty) : bool :=
  match t with
  | TUint _ | TInt _ | TBytes _ | TAddress | TAddrPay | TContract _ | TEnum _ _ => true
  | _ => false
  end.

(** ** Faixas dos tipos valor *)

Definition addr_bits : Z := 160.

(** Número de bits da representação de um tipo valor inteiro. *)
Definition bits (t : ty) : Z :=
  match t with
  | TUint n | TInt n => n
  | TBytes m => 8 * m
  | TAddress | TAddrPay | TContract _ => addr_bits
  | _ => 0
  end.

Definition fits_uint (n z : Z) : bool := (0 <=? z) && (z <? 2 ^ n).

Definition fits_int (n z : Z) : bool := (- 2 ^ (n - 1) <=? z) && (z <? 2 ^ (n - 1)).

(** [cabe(τ, z)] *)
Definition fits (t : ty) (z : Z) : bool :=
  match t with
  | TInt n => fits_int n z
  | TUint _ | TBytes _ | TAddress | TAddrPay | TContract _ => fits_uint (bits t) z
  | TEnum _ n => (0 <=? z) && (z <? n)
  | _ => false
  end.

(** [v] é um valor do tipo valor [t] (o caso de ponteiros está em [State.v]). *)
Definition vtype_ok (t : ty) (v : value) : bool :=
  match t, v with
  | TBool, VBool _ => true
  | TString, VStr _ => true
  | (TUint _ | TInt _ | TBytes _ | TAddress | TAddrPay | TContract _ | TEnum _ _), VInt z =>
      fits t z
  | _, _ => false
  end.

Definition zero_value (t : ty) : value :=
  match t with
  | TBool => VBool false
  | TString => VStr EmptyString
  | _ => VInt 0
  end.

(** ** Dados de revert e resultados *)

(** ** Valores profundos (seção "Valores", ADR 0013)

    [d ::= v | [d1, ..., dn] | <d1, ..., dn>]: o conteúdo de um objeto, sem
    referências nem caminhos. É o que atravessa a fronteira de uma transação:
    argumentos, retornos e resultados de getters, e também os argumentos de
    eventos e de erros customizados (ADR 0014). *)
Inductive dval : Type :=
| DVal (v : value)
| DArr (ds : list dval)
| DTup (ds : list dval).

Section DvalInd.
  Variable Pd : dval -> Prop.
  Hypothesis HVal : forall v, Pd (DVal v).
  Hypothesis HArr : forall ds, Forall Pd ds -> Pd (DArr ds).
  Hypothesis HTup : forall ds, Forall Pd ds -> Pd (DTup ds).

  Fixpoint dval_ind' (d : dval) : Pd d :=
    match d with
    | DVal v => HVal v
    | DArr ds =>
        HArr ds ((fix go (l : list dval) : Forall Pd l :=
                    match l with
                    | [] => Forall_nil _
                    | d1 :: l' => Forall_cons _ (dval_ind' d1) (go l')
                    end) ds)
    | DTup ds =>
        HTup ds ((fix go (l : list dval) : Forall Pd l :=
                    match l with
                    | [] => Forall_nil _
                    | d1 :: l' => Forall_cons _ (dval_ind' d1) (go l')
                    end) ds)
    end.
End DvalInd.

(** $\varepsilon ::= \varnothing \mid \mathsf{Error}(\beta) \mid \mathsf{Panic}(n)
    \mid \mathsf{Custom}(\mathit{sig}, \vec d)$. [RCustom] guarda a assinatura
    canônica do erro ([err_sig]) e os argumentos (ADR 0014). *)
Inductive revdata : Type :=
| RNone
| RError (msg : string)
| RPanic (code : Z)
| RCustom (sig : string) (args : list dval).

Definition panic_assert : Z := 1.      (** 0x01 *)
Definition panic_overflow : Z := 17.   (** 0x11 *)
Definition panic_div : Z := 18.        (** 0x12 *)
Definition panic_enum : Z := 33.       (** 0x21 *)
Definition panic_pop : Z := 49.        (** 0x31 *)
Definition panic_alloc : Z := 65.      (** 0x41 *)
Definition panic_index : Z := 50.      (** 0x32 *)

(** ** Assinaturas canônicas (seção "A fronteira ABI")

    O nome ABI de um tipo: structs como tuplas e enums como [uint8]. A
    assinatura de um erro é o nome seguido dos tipos dos parâmetros
    ([test_customErrorSignature]). *)
Definition digit (d : Z) : string :=
  match d with
  | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4"
  | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | _ => "9"
  end.

Fixpoint digits_go (k : nat) (n : Z) (acc : string) : string :=
  match k with
  | O => acc
  | S k' =>
      let acc' := (digit (n mod 10) ++ acc)%string in
      if n <? 10 then acc' else digits_go k' (n / 10) acc'
  end.

(** Representação decimal de [n >= 0] (80 dígitos bastam para [n < 2^256]). *)
Definition string_of_Z (n : Z) : string := digits_go 80 n "".

Fixpoint abi_name (t : ty) : string :=
  match t with
  | TBool => "bool"
  | TUint n => "uint" ++ string_of_Z n
  | TInt n => "int" ++ string_of_Z n
  | TBytes m => "bytes" ++ string_of_Z m
  | TAddress | TAddrPay | TContract _ => "address"
  | TString => "string"
  | TEnum _ _ => "uint8"
  | TStruct _ fs =>
      "(" ++ (fix go (l : list ty) : string :=
                match l with
                | [] => ""
                | [t1] => abi_name t1
                | t1 :: l' => abi_name t1 ++ "," ++ go l'
                end) fs ++ ")"
  | TArray t1 n => abi_name t1 ++ "[" ++ string_of_Z n ++ "]"
  | TDArray t1 => abi_name t1 ++ "[]"
  | TMem t1 => abi_name t1
  | TMapping _ _ => "mapping"
  end%string.

Definition abi_names (ts : list ty) : string :=
  (fix go (l : list ty) : string :=
     match l with
     | [] => ""
     | [t1] => abi_name t1
     | t1 :: l' => abi_name t1 ++ "," ++ go l'
     end%string) ts.

Definition err_sig (ed : error_decl) : string :=
  (base_name (er_name ed) ++ "(" ++ abi_names (er_params ed) ++ ")")%string.

(** Resultado de uma avaliação que pode reverter. *)
Inductive xres (A : Type) : Type :=
| XOk (a : A)
| XRev (e : revdata).
Arguments XOk {A} a.
Arguments XRev {A} e.

(** Os dados de revert de uma mensagem já avaliada ([msg_args]): nenhuma,
    ou [Error(s)]. *)
Definition msg_data (vs : list value) : option revdata :=
  match vs with
  | [] => Some RNone
  | [VStr s] => Some (RError s)
  | _ => None
  end.

(** ** Aritmética (tabela da seção "Aritmética") *)

Definition wrap_uint (n z : Z) : Z := z mod 2 ^ n.

(** [wrap(τ, z)]: redução à faixa em complemento de dois. *)
Definition wrap (t : ty) (z : Z) : Z :=
  match t with
  | TInt n => (z + 2 ^ (n - 1)) mod 2 ^ n - 2 ^ (n - 1)
  | _ => wrap_uint (bits t) z
  end.

(** [ajusta_m(τ, z)]: [z] se cabe; senão [Panic(0x11)] em [Chk] e [wrap(τ, z)]
    em [Wrap]. *)
Definition adjust (m : mode) (t : ty) (z : Z) : xres value :=
  if fits t z then XOk (VInt z)
  else match m with
       | Chk => XRev (RPanic panic_overflow)
       | Wrap => XOk (VInt (wrap t z))
       end.

(** [z1 ** z2], com [z2 >= 0] e [0^0 = 1]. A especificação dá
    [ajusta_m(τ, z1^z2)] ([pow_int_spec]); aqui, quando [z2] passa da largura,
    o resultado sai sem calcular a potência: [|z1| <= 1] dá [±1] ou [0];
    [|z1| >= 2] estoura em [Chk] e usa exponenciação modular em [Wrap]. *)
Definition pow_int (m : mode) (t : ty) (z1 z2 : Z) : xres value :=
  if z2 <=? bits t then adjust m t (z1 ^ z2)
  else if Z.abs z1 <=? 1 then adjust m t (if Z.even z2 then Z.abs z1 else z1)
  else match m with
       | Chk => XRev (RPanic panic_overflow)
       | Wrap => XOk (VInt (wrap t (Zpow_mod z1 z2 (2 ^ bits t))))
       end.

(** [z1 << z2] = [wrap(τ, z1 · 2^z2)] e [z1 >> z2] = [⌊z1 / 2^z2⌋]
    ([shl_spec], [shr_spec]); deslocamentos não verificam estouro. *)
Definition shl (t : ty) (z1 z2 : Z) : Z :=
  if z2 <? bits t then wrap t (z1 * 2 ^ z2) else 0.

Definition shr (t : ty) (z1 z2 : Z) : Z :=
  if z2 <? bits t then z1 / 2 ^ z2 else if z1 <? 0 then -1 else 0.

(** [&], [|] e [^] sobre a representação em complemento de dois. *)
Definition bitop (f : Z -> Z -> Z) (t : ty) (z1 z2 : Z) : Z :=
  wrap t (f (z1 mod 2 ^ bits t) (z2 mod 2 ^ bits t)).

Definition bitnot (t : ty) (z : Z) : Z :=
  if is_signed t then - z - 1 else 2 ^ bits t - 1 - z.

(** [op_m(⊕, τ, v1, v2)], com [τ] o tipo anotado da operação. [None] modela
    uma configuração presa (operandos que a tipagem exclui). *)
Definition eval_binop (op : binop) (t : ty) (m : mode) (v1 v2 : value)
    : option (xres value) :=
  match v1, v2 with
  | VInt z1, VInt z2 =>
      match op with
      | BAdd => if is_int t then Some (adjust m t (z1 + z2)) else None
      | BSub => if is_int t then Some (adjust m t (z1 - z2)) else None
      | BMul => if is_int t then Some (adjust m t (z1 * z2)) else None
      | BDiv =>
          if is_int t then
            Some (if z2 =? 0 then XRev (RPanic panic_div) else adjust m t (Z.quot z1 z2))
          else None
      | BMod =>
          if is_int t then
            Some (if z2 =? 0 then XRev (RPanic panic_div) else XOk (VInt (Z.rem z1 z2)))
          else None
      | BExp => if is_int t && (0 <=? z2) then Some (pow_int m t z1 z2) else None
      | BShl =>
          if (is_int t || is_bytes t) && (0 <=? z2) then Some (XOk (VInt (shl t z1 z2)))
          else None
      | BShr =>
          if (is_int t || is_bytes t) && (0 <=? z2) then Some (XOk (VInt (shr t z1 z2)))
          else None
      | BBitAnd =>
          if is_int t || is_bytes t then Some (XOk (VInt (bitop Z.land t z1 z2))) else None
      | BBitOr =>
          if is_int t || is_bytes t then Some (XOk (VInt (bitop Z.lor t z1 z2))) else None
      | BBitXor =>
          if is_int t || is_bytes t then Some (XOk (VInt (bitop Z.lxor t z1 z2))) else None
      | BEq => Some (XOk (VBool (z1 =? z2)))
      | BNe => Some (XOk (VBool (negb (z1 =? z2))))
      | BLt => Some (XOk (VBool (z1 <? z2)))
      | BLe => Some (XOk (VBool (z1 <=? z2)))
      | BGt => Some (XOk (VBool (z2 <? z1)))
      | BGe => Some (XOk (VBool (z2 <=? z1)))
      end
  | VBool b1, VBool b2 =>
      match op with
      | BEq => Some (XOk (VBool (Bool.eqb b1 b2)))
      | BNe => Some (XOk (VBool (negb (Bool.eqb b1 b2))))
      | _ => None
      end
  | _, _ => None
  end.

(** [un_m(⊖, τ, v)]: [-] só em [intN]; [~] em inteiros e [bytesM]. *)
Definition eval_unop (op : unop) (t : ty) (m : mode) (v : value) : option (xres value) :=
  match op, v with
  | UNot, VBool b => Some (XOk (VBool (negb b)))
  | UNeg, VInt z => if is_signed t then Some (adjust m t (- z)) else None
  | UBitNot, VInt z => if is_int t || is_bytes t then Some (XOk (VInt (bitnot t z))) else None
  | _, _ => None
  end.

(** ** Conversões *)

(** [τ1 ⇝ₑ τ2] (seção "Conversões explícitas") entre tipos valor não literais,
    no fragmento: as regras CE-Impl (sem literais), CE-Int, CE-Bytes, CE-UB,
    CE-Addr e CE-Con, e CE-Enum entre inteiros sem sinal e enums. Na forma anotada, as
    conversões implícitas também são [conv]. *)
Definition conv_ok (t1 t2 : ty) : bool :=
  match t1, t2 with
  | TBool, TBool | TAddress, TAddress => true
  | TAddrPay, TAddrPay | TAddress, TAddrPay | TAddrPay, TAddress => true
  | (TAddress | TAddrPay), TContract _ | TContract _, TAddress => true
  | TContract d1, TContract d2 => String.eqb d1 d2
  | (TUint n1 | TInt n1), (TUint n2 | TInt n2) =>
      Bool.eqb (is_signed t1) (is_signed t2) || (n1 =? n2)
  | TBytes _, TBytes _ => true
  | TUint n, TBytes m | TBytes m, TUint n => n =? 8 * m
  | TUint n, TAddress | TAddress, TUint n => n =? addr_bits
  | TBytes m, TAddress | TAddress, TBytes m => 8 * m =? addr_bits
  | TUint _, TEnum _ _ | TEnum _ _, TUint _ => true
  | TEnum e1 n1, TEnum e2 n2 => String.eqb e1 e2 && (n1 =? n2)
  | _, _ => false
  end.

(** [conv(τ1, τ2, z)]: [wrap] entre inteiros; [bytesM] truncado ou completado
    à direita; identidade nos demais casos. *)
Definition conv_int (t1 t2 : ty) (z : Z) : Z :=
  match t1, t2 with
  | TBytes m1, TBytes m2 =>
      if m2 <? m1 then z / 2 ^ (8 * (m1 - m2)) else z * 2 ^ (8 * (m2 - m1))
  | _, _ => if is_int t1 && is_int t2 then wrap t2 z else z
  end.

(** Uma conversão para enum reverte com [Panic(0x21)] fora da faixa. *)
Definition eval_conv (t1 t2 : ty) (v : value) : option (xres value) :=
  if conv_ok t1 t2 then
    match t1, v with
    | TBool, VBool b => Some (XOk (VBool b))
    | TBool, _ => None
    | _, VInt z =>
        match t2 with
        | TEnum _ n =>
            Some (if (0 <=? z) && (z <? n) then XOk (VInt z) else XRev (RPanic panic_enum))
        | _ => Some (XOk (VInt (conv_int t1 t2 z)))
        end
    | _, _ => None
    end
  else None.

(** [z[i]] de um [bytesM]: o byte [i], ou [Panic(0x32)]. *)
Definition byte_at (m z i : Z) : xres value :=
  if (0 <=? i) && (i <? m) then XOk (VInt (z / 2 ^ (8 * (m - 1 - i)) mod 256))
  else XRev (RPanic panic_index).

(** ** Tipos dos operadores (seção "Operadores", sem os casos literais)

    [unop_ty ⊖ τ] e [binop_ty ⊕ τ τ2] dão o tipo do resultado, com [τ] o tipo
    anotado (o tipo comum, ou a base em [**], [<<] e [>>]) e [τ2] o tipo do
    segundo operando. *)
Definition unop_ty (op : unop) (t : ty) : option ty :=
  match op, t with
  | UNot, TBool => Some TBool
  | UNeg, TInt n => Some (TInt n)
  | UBitNot, (TUint _ | TInt _ | TBytes _) => Some t
  | _, _ => None
  end.

Definition binop_ty (op : binop) (t t2 : ty) : option ty :=
  match op with
  | BAdd | BSub | BMul | BDiv | BMod => if is_int t && ty_eqb t2 t then Some t else None
  | BExp => if is_int t && is_uint t2 then Some t else None
  | BShl | BShr => if (is_int t || is_bytes t) && is_uint t2 then Some t else None
  | BBitAnd | BBitOr | BBitXor =>
      if (is_int t || is_bytes t) && ty_eqb t2 t then Some t else None
  | BEq | BNe => if is_word t && ty_eqb t2 t then Some TBool else None
  | BLt | BLe | BGt | BGe => if is_ordered t && ty_eqb t2 t then Some TBool else None
  end.

(** Uma string como inteiro: os bytes em base 256, depois de um [1] que
    distingue os comprimentos (injetiva). *)
Fixpoint str_key_go (s : string) (acc : Z) : Z :=
  match s with
  | EmptyString => acc
  | String c s' => str_key_go s' (acc * 256 + Z.of_N (Ascii.N_of_ascii c))
  end.

Definition str_key (s : string) : Z := str_key_go s 1.

(** UTF-8 bem formado (tabela 3-7 do Unicode): sem formas longas demais, sem
    surrogates e até U+10FFFF. Um literal de string só converte para [string]
    se for UTF-8 válido; um [\xNN] pode produzir bytes inválidos, que só
    convertem para [bytesM] ([type/string-literal-invalid-utf8]). *)
Definition byte_of (c : Ascii.ascii) : Z := Z.of_N (Ascii.N_of_ascii c).

Definition in_range (lo hi x : Z) : bool := (lo <=? x) && (x <=? hi).

(** O segundo byte de uma sequência que começa com [b]. *)
Definition second_ok (b x : Z) : bool :=
  if b =? 224 then in_range 160 191 x          (* E0: A0..BF *)
  else if b =? 237 then in_range 128 159 x     (* ED: 80..9F *)
  else if b =? 240 then in_range 144 191 x     (* F0: 90..BF *)
  else if b =? 244 then in_range 128 143 x     (* F4: 80..8F *)
  else in_range 128 191 x.

Fixpoint utf8_ok (s : string) : bool :=
  match s with
  | EmptyString => true
  | String c s1 =>
      let b := byte_of c in
      if b <? 128 then utf8_ok s1
      else if in_range 194 223 b then
        match s1 with
        | String c1 s2 => in_range 128 191 (byte_of c1) && utf8_ok s2
        | EmptyString => false
        end
      else if in_range 224 239 b then
        match s1 with
        | String c1 (String c2 s3) =>
            second_ok b (byte_of c1) && in_range 128 191 (byte_of c2) && utf8_ok s3
        | _ => false
        end
      else if in_range 240 244 b then
        match s1 with
        | String c1 (String c2 (String c3 s4)) =>
            second_ok b (byte_of c1) && in_range 128 191 (byte_of c2)
            && in_range 128 191 (byte_of c3) && utf8_ok s4
        | _ => false
        end
      else false
  end.

(** Codificação de chaves de mapeamento como inteiros. A codificação é
    injetiva para cada tipo de chave, e cada mapeamento tem um único tipo. *)
Definition key_of (v : value) : option Z :=
  match v with
  | VBool b => Some (if b then 1 else 0)
  | VInt z => Some z
  | VStr s => Some (str_key s)
  | VPtr _ _ | VRef _ => None
  end.

(** ** Lemas sobre faixas *)

Lemma fits_uint_spec : forall n z, fits_uint n z = true <-> 0 <= z < 2 ^ n.
Proof.
  intros. unfold fits_uint. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. tauto.
Qed.

Lemma fits_int_spec : forall n z,
  fits_int n z = true <-> - 2 ^ (n - 1) <= z < 2 ^ (n - 1).
Proof.
  intros. unfold fits_int. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. tauto.
Qed.

Lemma valid_width_pos : forall n, valid_width n = true -> 0 < n.
Proof.
  intros n H. unfold valid_width in H.
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
  apply Z.leb_le in H. lia.
Qed.

Lemma valid_width_ge8 : forall n, valid_width n = true -> 8 <= n.
Proof.
  intros n H. unfold valid_width in H.
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
  now apply Z.leb_le in H.
Qed.

Lemma valid_bytes_pos : forall m, valid_bytes m = true -> 1 <= m.
Proof.
  intros m H. unfold valid_bytes in H. apply andb_true_iff in H as [H _].
  now apply Z.leb_le in H.
Qed.

(** Tipos inteiros e [bytesM] bem formados têm pelo menos 8 bits. *)
Definition num_ty (t : ty) : bool := is_int t || is_bytes t.

Lemma bits_ge8 : forall t, wf_ty t = true -> num_ty t = true -> 8 <= bits t.
Proof.
  intros [] Hw Hn; simpl in Hw, Hn; try discriminate; unfold bits.
  - now apply valid_width_ge8.
  - now apply valid_width_ge8.
  - apply valid_bytes_pos in Hw. lia.
Qed.

Lemma pow2_double : forall n, 0 < n -> 2 ^ n = 2 * 2 ^ (n - 1).
Proof.
  intros n Hn. replace n with (Z.succ (n - 1)) at 1 by lia.
  rewrite Z.pow_succ_r by lia. reflexivity.
Qed.

(** Faixa de um tipo numérico: [lo t <= z < hi t]. *)
Definition lo (t : ty) : Z := if is_signed t then - 2 ^ (bits t - 1) else 0.
Definition hi (t : ty) : Z := if is_signed t then 2 ^ (bits t - 1) else 2 ^ bits t.

Lemma fits_range : forall t z,
  num_ty t = true -> fits t z = true <-> lo t <= z < hi t.
Proof.
  intros [] z H; simpl in *; try discriminate; unfold lo, hi; simpl;
    first [apply fits_int_spec | apply fits_uint_spec].
Qed.

Lemma hi_pos : forall t, wf_ty t = true -> num_ty t = true -> 0 < hi t.
Proof.
  intros t Hw Hn. pose proof (bits_ge8 t Hw Hn). unfold hi.
  destruct (is_signed t); apply Z.pow_pos_nonneg; lia.
Qed.

Lemma lo_nonpos : forall t, lo t <= 0.
Proof.
  intros t. unfold lo. destruct (is_signed t); [|lia].
  assert (0 <= 2 ^ (bits t - 1)) by (apply Z.pow_nonneg; lia). lia.
Qed.

(** A faixa tem [2^bits] elementos. *)
Lemma hi_lo : forall t, wf_ty t = true -> num_ty t = true -> hi t - lo t = 2 ^ bits t.
Proof.
  intros t Hw Hn. pose proof (bits_ge8 t Hw Hn). unfold hi, lo.
  destruct (is_signed t); [|lia]. rewrite (pow2_double (bits t)) by lia. lia.
Qed.

(** [wrap] como redução módulo [2^bits] para a faixa do tipo. *)
Lemma wrap_lo : forall t z, num_ty t = true ->
  wrap t z = (z - lo t) mod 2 ^ bits t + lo t.
Proof.
  intros [] z H; simpl in *; try discriminate; unfold lo, wrap_uint; simpl.
  - rewrite Z.sub_0_r, Z.add_0_r. reflexivity.
  - replace (z - - 2 ^ (n - 1)) with (z + 2 ^ (n - 1)) by lia. lia.
  - rewrite Z.sub_0_r, Z.add_0_r. reflexivity.
Qed.

Lemma zero_fits : forall t, wf_ty t = true -> num_ty t = true -> fits t 0 = true.
Proof.
  intros t Hw Hn. apply fits_range; auto.
  pose proof (hi_pos t Hw Hn). pose proof (lo_nonpos t). lia.
Qed.

Lemma wrap_fits : forall t z, wf_ty t = true -> num_ty t = true -> fits t (wrap t z) = true.
Proof.
  intros t z Hw Hn. apply fits_range; auto. rewrite wrap_lo by auto.
  pose proof (hi_lo t Hw Hn).
  assert (0 < 2 ^ bits t) by (apply Z.pow_pos_nonneg; pose proof (bits_ge8 t Hw Hn); lia).
  pose proof (Z.mod_pos_bound (z - lo t) (2 ^ bits t) ltac:(lia)). lia.
Qed.

(** Valores que já cabem não mudam com [wrap]. *)
Lemma wrap_id : forall t z, wf_ty t = true -> num_ty t = true -> fits t z = true ->
  wrap t z = z.
Proof.
  intros t z Hw Hn Hf. apply fits_range in Hf; auto. rewrite wrap_lo by auto.
  pose proof (hi_lo t Hw Hn). rewrite Z.mod_small by lia. lia.
Qed.

(** [wrap] só depende de [z] módulo [2^bits]. *)
Lemma wrap_mod : forall t z, num_ty t = true -> wf_ty t = true ->
  wrap t (z mod 2 ^ bits t) = wrap t z.
Proof.
  intros t z Hn Hw. rewrite !wrap_lo by auto.
  assert (0 < 2 ^ bits t) by (apply Z.pow_pos_nonneg; pose proof (bits_ge8 t Hw Hn); lia).
  rewrite Zminus_mod_idemp_l. reflexivity.
Qed.

Lemma adjust_ok : forall m t z v,
  wf_ty t = true -> num_ty t = true ->
  adjust m t z = XOk v -> exists z', v = VInt z' /\ fits t z' = true.
Proof.
  intros m t z v Hw Hn H. unfold adjust in H.
  destruct (fits t z) eqn:F.
  - injection H as <-. eauto.
  - destruct m; [discriminate|]. injection H as <-. eexists. split; [reflexivity|].
    now apply wrap_fits.
Qed.

(** Aritmética checked nunca dá wrap (teorema desejável, seção 3 do PLANO):
    em [Chk], um resultado normal é o valor matemático exato e cabe no tipo. *)
Theorem checked_no_wrap : forall t z v,
  adjust Chk t z = XOk v -> v = VInt z /\ fits t z = true.
Proof.
  intros t z v H. unfold adjust in H.
  destruct (fits t z) eqn:F; [|discriminate].
  injection H as <-. auto.
Qed.

Lemma vtype_ok_value_type : forall t v, vtype_ok t v = true -> is_value_type t = true.
Proof. intros [] [] H; simpl in *; congruence. Qed.

(** Para tipos numéricos, ser valor do tipo é ser um inteiro que cabe. *)
Lemma vtype_num : forall t v, num_ty t = true ->
  vtype_ok t v = true <-> exists z, v = VInt z /\ fits t z = true.
Proof.
  intros t v Hn. split.
  - intro H. destruct t; try discriminate Hn; destruct v; simpl in H; try discriminate; eauto.
  - intros [z [-> Hf]]. destruct t; try discriminate Hn; exact Hf.
Qed.

Lemma zero_value_ok : forall t, wf_vty t = true -> vtype_ok t (zero_value t) = true.
Proof.
  intros t H. apply andb_true_iff in H as [Hv Hw].
  destruct t; simpl in *; try discriminate; try reflexivity;
    try (apply (zero_fits (TUint n)) || apply (zero_fits (TInt n))
         || apply (zero_fits (TBytes m)); auto).
  apply andb_true_iff in Hw as [H1 _]. apply Z.leb_le in H1. apply Z.ltb_lt. lia.
Qed.

Lemma key_of_value_type : forall t v,
  vtype_ok t v = true -> exists k, key_of v = Some k.
Proof. intros [] [] H; simpl in *; try discriminate; eauto. Qed.

(** ** Fidelidade das definições eficientes à especificação *)

Lemma pow2_pos : forall t, wf_ty t = true -> num_ty t = true -> 0 < 2 ^ bits t.
Proof. intros t Hw Hn. pose proof (bits_ge8 t Hw Hn). apply Z.pow_pos_nonneg; lia. Qed.

(** A faixa de um tipo numérico fica dentro de [(-2^bits, 2^bits)]. *)
Lemma fits_abs : forall t z, wf_ty t = true -> num_ty t = true -> fits t z = true ->
  Z.abs z < 2 ^ bits t.
Proof.
  intros t z Hw Hn Hf. apply fits_range in Hf; auto.
  pose proof (hi_lo t Hw Hn). pose proof (lo_nonpos t).
  assert (0 < hi t) by (apply hi_pos; auto). lia.
Qed.

Lemma big_not_fits : forall t z, wf_ty t = true -> num_ty t = true ->
  2 ^ bits t <= Z.abs z -> fits t z = false.
Proof.
  intros t z Hw Hn Hb. destruct (fits t z) eqn:F; auto.
  pose proof (fits_abs t z Hw Hn F). lia.
Qed.

Theorem shl_spec : forall t z1 z2, wf_ty t = true -> num_ty t = true -> 0 <= z2 ->
  shl t z1 z2 = wrap t (z1 * 2 ^ z2).
Proof.
  intros t z1 z2 Hw Hn H2. unfold shl. destruct (Z.ltb_spec z2 (bits t)); auto.
  rewrite <- wrap_mod by auto.
  replace z2 with ((z2 - bits t) + bits t) by lia.
  rewrite Z.pow_add_r by (pose proof (bits_ge8 t Hw Hn); lia).
  rewrite Z.mul_assoc, Z.mod_mul by (pose proof (pow2_pos t Hw Hn); lia).
  symmetry. apply wrap_id; auto. now apply zero_fits.
Qed.

Theorem shr_spec : forall t z1 z2, wf_ty t = true -> num_ty t = true -> fits t z1 = true ->
  0 <= z2 -> shr t z1 z2 = z1 / 2 ^ z2.
Proof.
  intros t z1 z2 Hw Hn Hf H2. unfold shr. destruct (Z.ltb_spec z2 (bits t)); auto.
  pose proof (fits_abs t z1 Hw Hn Hf) as Ha.
  assert (Hp : 2 ^ bits t <= 2 ^ z2) by (apply Z.pow_le_mono_r; lia).
  destruct (Z.ltb_spec z1 0).
  - apply (Z.div_unique z1 (2 ^ z2) (-1) (z1 + 2 ^ z2)); lia.
  - symmetry. apply Z.div_small. lia.
Qed.

Lemma pow_m1_l : forall e, 0 <= e -> (-1) ^ e = if Z.even e then 1 else -1.
Proof.
  intros e He. destruct (Z.even e) eqn:E.
  - apply Z.even_spec in E as [k ->]. rewrite Z.pow_mul_r by lia.
    change ((-1) ^ 2) with 1. apply Z.pow_1_l. lia.
  - assert (Ho : Z.odd e = true) by (rewrite <- Z.negb_even, E; reflexivity).
    apply Z.odd_spec in Ho as [k ->].
    rewrite Z.pow_add_r, Z.pow_mul_r by lia.
    change ((-1) ^ 2) with 1. rewrite Z.pow_1_l by lia. reflexivity.
Qed.

Theorem pow_int_spec : forall m t z1 z2, wf_ty t = true -> is_int t = true ->
  0 <= z2 -> pow_int m t z1 z2 = adjust m t (z1 ^ z2).
Proof.
  intros m t z1 z2 Hw Hi H2.
  assert (Hn : num_ty t = true) by (unfold num_ty; rewrite Hi; reflexivity).
  pose proof (bits_ge8 t Hw Hn) as Hb.
  unfold pow_int. destruct (Z.leb_spec z2 (bits t)); auto.
  destruct (Z.leb_spec (Z.abs z1) 1).
  - f_equal. assert (z1 = -1 \/ z1 = 0 \/ z1 = 1) as [-> | [-> | ->]] by lia.
    + rewrite pow_m1_l by lia. destruct (Z.even z2); reflexivity.
    + rewrite Z.pow_0_l by lia. destruct (Z.even z2); reflexivity.
    + rewrite Z.pow_1_l by lia. destruct (Z.even z2); reflexivity.
  - assert (Hbig : fits t (z1 ^ z2) = false).
    { apply big_not_fits; auto. rewrite Z.abs_pow.
      apply Z.le_trans with (2 ^ z2).
      - apply Z.pow_le_mono_r; lia.
      - apply Z.pow_le_mono_l; lia. }
    unfold adjust. rewrite Hbig. destruct m; auto.
    rewrite Zpow_mod_correct by (pose proof (pow2_pos t Hw Hn); lia).
    rewrite wrap_mod by auto. reflexivity.
Qed.

(** ** Segurança dos operadores: operandos do tipo certo dão um resultado do
    tipo certo, ou um revert. *)

Definition res_vt (t : ty) (r : xres value) : Prop :=
  forall v, r = XOk v -> vtype_ok t v = true.

Lemma num_vt : forall t z, num_ty t = true -> fits t z = true -> vtype_ok t (VInt z) = true.
Proof. intros t z Hn Hf. apply vtype_num; eauto. Qed.

Lemma adjust_vt : forall m t z, wf_ty t = true -> num_ty t = true -> res_vt t (adjust m t z).
Proof.
  intros m t z Hw Hn v Hv. destruct (adjust_ok m t z v Hw Hn Hv) as [z' [-> Hf]].
  now apply num_vt.
Qed.

Lemma ok_vt : forall t z, num_ty t = true -> fits t z = true -> res_vt t (XOk (VInt z)).
Proof. intros t z Hn Hf v Hv. injection Hv as <-. now apply num_vt. Qed.

Lemma wrap_vt : forall t z, wf_ty t = true -> num_ty t = true -> res_vt t (XOk (VInt (wrap t z))).
Proof. intros. apply ok_vt; auto. now apply wrap_fits. Qed.

Lemma rev_vt : forall t e, res_vt t (XRev e).
Proof. intros t e v H. discriminate. Qed.

Lemma bool_vt : forall b, res_vt TBool (XOk (VBool b)).
Proof. intros b v H. injection H as <-. reflexivity. Qed.

Lemma rem_fits : forall t z1 z2, wf_ty t = true -> is_int t = true ->
  fits t z1 = true -> fits t z2 = true -> z2 <> 0 -> fits t (Z.rem z1 z2) = true.
Proof.
  intros t z1 z2 Hw Hi H1 H2 Hz.
  assert (Hn : num_ty t = true) by (unfold num_ty; rewrite Hi; reflexivity).
  apply fits_range in H1; auto. apply fits_range in H2; auto. apply fits_range; auto.
  pose proof (Z.rem_bound_abs z1 z2 Hz).
  destruct t; try discriminate; unfold lo, hi in *; simpl in *.
  - pose proof (Z.rem_nonneg z1 z2 Hz ltac:(lia)). lia.
  - lia.
Qed.

Lemma shr_fits : forall t z1 z2, wf_ty t = true -> num_ty t = true ->
  fits t z1 = true -> 0 <= z2 -> fits t (shr t z1 z2) = true.
Proof.
  intros t z1 z2 Hw Hn Hf H2. rewrite shr_spec by auto.
  apply fits_range in Hf; auto. apply fits_range; auto.
  pose proof (lo_nonpos t). assert (0 < hi t) by (apply hi_pos; auto).
  assert (Hp : 0 < 2 ^ z2) by (apply Z.pow_pos_nonneg; lia).
  destruct (Z.leb_spec 0 z1).
  - split.
    + pose proof (Z.div_pos z1 (2 ^ z2) ltac:(lia) Hp). lia.
    + assert (z1 / 2 ^ z2 <= z1) by (apply Z.div_le_upper_bound; nia). lia.
  - split.
    + assert (z1 <= z1 / 2 ^ z2) by (apply Z.div_le_lower_bound; nia). lia.
    + assert (z1 / 2 ^ z2 <= 0) by (apply Z.div_le_upper_bound; lia). lia.
Qed.

Lemma bitnot_fits : forall t z, wf_ty t = true -> num_ty t = true ->
  fits t z = true -> fits t (bitnot t z) = true.
Proof.
  intros t z Hw Hn Hf. apply fits_range in Hf; auto. apply fits_range; auto. unfold bitnot.
  unfold lo, hi in *. destruct (is_signed t); lia.
Qed.

Lemma int_num : forall t, is_int t = true -> num_ty t = true.
Proof. intros t H. unfold num_ty. now rewrite H. Qed.

Lemma bytes_num : forall t, is_bytes t = true -> num_ty t = true.
Proof. intros t H. unfold num_ty. rewrite H. apply orb_true_r. Qed.

Ltac num_val H :=
  let z := fresh "z" in let Hz := fresh "Hz" in let Hf := fresh "Hf" in
  apply vtype_num in H as [z [Hz Hf]]; [subst|].

Theorem binop_safe : forall op t t2 tr m v1 v2,
  binop_ty op t t2 = Some tr -> wf_vty t = true -> wf_vty t2 = true ->
  vtype_ok t v1 = true -> vtype_ok t2 v2 = true ->
  exists r, eval_binop op t m v1 v2 = Some r /\ res_vt tr r.
Proof.
  intros op t t2 tr m v1 v2 Hty Hw1 Hw2 H1 H2.
  apply andb_true_iff in Hw1 as [_ Hw1]. apply andb_true_iff in Hw2 as [_ Hw2].
  destruct op; simpl in Hty.
  (* aritmética: + - * / % *)
  1-5: destruct (is_int t) eqn:Hi; [|discriminate];
       destruct (ty_eqb_spec t2 t); [|discriminate]; subst; injection Hty as <-;
       pose proof (int_num t Hi) as Hn;
       num_val H1; auto; num_val H2; auto; simpl; rewrite Hi; eexists; split; try reflexivity.
  1-3: apply adjust_vt; auto.
  1: destruct (z0 =? 0); [apply rev_vt | apply adjust_vt; auto].
  1: destruct (Z.eqb_spec z0 0); [apply rev_vt | apply ok_vt; auto; now apply rem_fits].
  (* ** *)
  1: destruct (is_int t) eqn:Hi; [|discriminate]; destruct t2; try discriminate;
     injection Hty as <-; pose proof (int_num t Hi) as Hn;
     num_val H1; auto; num_val H2; [|reflexivity];
     apply fits_uint_spec in Hf0; simpl; rewrite Hi;
     destruct (Z.leb_spec 0 z0); [|lia]; simpl; eexists; split; [reflexivity|];
     rewrite pow_int_spec by (auto; lia); apply adjust_vt; auto.
  (* << >> *)
  1-2: destruct (is_int t || is_bytes t) eqn:Hib; [|discriminate]; destruct t2; try discriminate;
       injection Hty as <-;
       assert (Hn : num_ty t = true) by exact Hib;
       num_val H1; auto; num_val H2; [|reflexivity];
       apply fits_uint_spec in Hf0; simpl; rewrite Hib;
       destruct (Z.leb_spec 0 z0); [|lia]; simpl; eexists; split; [reflexivity|].
  1: rewrite shl_spec by auto; apply wrap_vt; auto.
  1: apply ok_vt; auto; now apply shr_fits.
  (* & | ^ *)
  1-3: destruct (is_int t || is_bytes t) eqn:Hib; [|discriminate];
       destruct (ty_eqb_spec t2 t); [|discriminate]; subst; injection Hty as <-;
       assert (Hn : num_ty t = true) by exact Hib;
       num_val H1; auto; num_val H2; auto; simpl; rewrite Hib;
       eexists; split; [reflexivity|]; apply wrap_vt; auto.
  (* comparações *)
  all: destruct (ty_eqb_spec t2 t); [|rewrite andb_false_r in Hty; discriminate]; subst;
       rewrite andb_true_r in Hty;
       match type of Hty with
       | (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate]
       end; injection Hty as <-;
       destruct t; simpl in Hc; try discriminate;
       destruct v1; simpl in H1; try discriminate; destruct v2; simpl in H2; try discriminate;
       simpl; eexists; split; try reflexivity; apply bool_vt.
Qed.

Theorem unop_safe : forall op t tr m v,
  unop_ty op t = Some tr -> wf_vty t = true -> vtype_ok t v = true ->
  exists r, eval_unop op t m v = Some r /\ res_vt tr r.
Proof.
  intros op t tr m v Hty Hw H. apply andb_true_iff in Hw as [_ Hw].
  destruct op, t; simpl in Hty; try discriminate; injection Hty as <-.
  - destruct v; simpl in H; try discriminate. simpl. eexists. split; [reflexivity|].
    apply bool_vt.
  - num_val H; [|reflexivity]. simpl. eexists. split; [reflexivity|]. apply adjust_vt; auto.
  - num_val H; [|reflexivity]. simpl. eexists. split; [reflexivity|].
    apply ok_vt; [reflexivity|]. apply bitnot_fits; auto.
  - num_val H; [|reflexivity]. simpl. eexists. split; [reflexivity|].
    apply ok_vt; [reflexivity|]. apply bitnot_fits; auto.
  - num_val H; [|reflexivity]. simpl. eexists. split; [reflexivity|].
    apply ok_vt; [reflexivity|]. apply bitnot_fits; auto.
Qed.

Lemma bytes_conv_fits : forall m1 m2 z, valid_bytes m1 = true -> valid_bytes m2 = true ->
  fits_uint (8 * m1) z = true ->
  fits_uint (8 * m2) (if m2 <? m1 then z / 2 ^ (8 * (m1 - m2)) else z * 2 ^ (8 * (m2 - m1)))
  = true.
Proof.
  intros m1 m2 z H1 H2 Hf. apply valid_bytes_pos in H1, H2.
  apply fits_uint_spec in Hf. apply fits_uint_spec. destruct (Z.ltb_spec m2 m1).
  - assert (Hp : 0 < 2 ^ (8 * (m1 - m2))) by (apply Z.pow_pos_nonneg; lia).
    split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
    rewrite <- Z.pow_add_r by lia.
    match goal with |- _ < 2 ^ ?e => replace e with (8 * m1) by lia end. lia.
  - assert (Hp : 0 < 2 ^ (8 * (m2 - m1))) by (apply Z.pow_pos_nonneg; lia).
    split; [nia|].
    replace (2 ^ (8 * m2)) with (2 ^ (8 * m1) * 2 ^ (8 * (m2 - m1))).
    + nia.
    + rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma fits_vt : forall t z, fits t z = true -> vtype_ok t (VInt z) = true.
Proof. intros [] z H; simpl in *; try discriminate; exact H. Qed.

Lemma enum_uint_fits : forall e n' n z,
  wf_ty (TEnum e n') = true -> valid_width n = true -> fits (TEnum e n') z = true ->
  fits (TUint n) z = true.
Proof.
  intros e n' n z Hw Hn H. simpl in *.
  apply andb_true_iff in Hw as [_ Hw]. apply Z.leb_le in Hw.
  apply andb_true_iff in H as [Ha Hb]. apply Z.leb_le in Ha. apply Z.ltb_lt in Hb.
  pose proof (valid_width_ge8 _ Hn).
  assert (2 ^ 8 <= 2 ^ n) by (apply Z.pow_le_mono_r; lia).
  unfold fits_uint. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Theorem conv_safe : forall t1 t2 v,
  conv_ok t1 t2 = true -> wf_vty t1 = true -> wf_vty t2 = true -> vtype_ok t1 v = true ->
  exists r, eval_conv t1 t2 v = Some r /\ res_vt t2 r.
Proof.
  intros t1 t2 v Hc Hw1 Hw2 H.
  apply andb_true_iff in Hw1 as [_ Hw1]. apply andb_true_iff in Hw2 as [_ Hw2].
  unfold eval_conv. rewrite Hc.
  destruct t1, t2; simpl in Hc; try discriminate;
    destruct v; try discriminate H; eexists; (split; [reflexivity|]);
    try (match goal with |- res_vt _ (if ?c then _ else _) => destruct c eqn:Ee end;
         [intros v' Hv'; injection Hv' as <-; apply fits_vt; exact Ee | apply rev_vt]);
    intros v' Hv'; injection Hv' as <-; try reflexivity; apply fits_vt;
    unfold conv_int; cbn [is_int andb];
    first
      [ exact H
      | solve [eapply enum_uint_fits; eauto]
      | apply (wrap_fits (TUint _) z); auto
      | apply (wrap_fits (TInt _) z); auto
      | apply bytes_conv_fits; auto
      | apply Z.eqb_eq in Hc; cbn [fits vtype_ok bits] in H |- *;
        first [ subst; exact H | rewrite <- Hc; exact H | rewrite Hc; exact H
              | rewrite Hc in H; exact H | rewrite <- Hc in H; exact H ] ].
Qed.

Lemma byte_at_vt : forall m z i, res_vt (TBytes 1) (byte_at m z i).
Proof.
  intros m z i. unfold byte_at. destruct (_ && _); [|apply rev_vt].
  apply ok_vt; [reflexivity|]. apply fits_uint_spec.
  change (2 ^ bits (TBytes 1)) with 256. apply Z.mod_pos_bound. lia.
Qed.
