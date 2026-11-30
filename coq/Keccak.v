(** * Keccak — o hash [keccak256] e a codificação ABI dos tipos valor

    F11a (ADR 0026): o MiniSol aceita [keccak256(abi.encode(e1, ..., en))] e
    [keccak256(abi.encodePacked(e1, ..., en))] com argumentos de tipo valor
    (seção "Semântica de expressões" da especificação). Este arquivo define as
    duas partes do resultado, ambas executáveis e sem axiomas:

    - [keccak256 : list Z -> Z]: o Keccak-256 da proposta original do Keccak
      (o do Ethereum, com o preenchimento [0x01 ... 0x80], diferente do SHA3-256
      padronizado), sobre uma sequência de bytes. A permutação Keccak-f[1600]
      trabalha com 25 palavras de 64 bits ([Z] em [0, 2^64)). O resultado é o
      [bytes32] lido em ordem big-endian, como o MiniSol representa [bytesM].
      Os exemplos do fim do arquivo conferem, por cálculo no Rocq, os vetores
      calculados com outra implementação ([cast keccak] do Foundry), inclusive
      os tamanhos em torno de um bloco (135, 136 e 137 bytes).

    - [abi_enc packed ts vs]: a codificação dos valores [vs], de tipos [ts],
      por [abi.encode] (cada valor numa palavra de 32 bytes) ou
      [abi.encodePacked] (cada valor no tamanho do seu tipo). *)

From Stdlib Require Import ZArith List Bool Lia.
From SolPbt Require Import Syntax Values.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Keccak-f[1600] *)

Definition mask64 : Z := 2 ^ 64 - 1.

(** Rotação à esquerda de uma palavra de 64 bits por [r], com [p = 2^r] e
    [q = 2^(64-r)]: [(x · 2^r) mod 2^64 + ⌊x / 2^(64-r)⌋]. Os deslocamentos de ρ
    são os da especificação do Keccak; as potências vêm escritas em [keccak_round]. *)
Definition rot (p q x : Z) : Z := Z.lor (Z.land (x * p) mask64) (x / q).

Definition round_constants : list Z :=
  [0x0000000000000001; 0x0000000000008082; 0x800000000000808A; 0x8000000080008000;
   0x000000000000808B; 0x0000000080000001; 0x8000000080008081; 0x8000000000008009;
   0x000000000000008A; 0x0000000000000088; 0x0000000080008009; 0x000000008000000A;
   0x000000008000808B; 0x800000000000008B; 0x8000000000008089; 0x8000000000008003;
   0x8000000000008002; 0x8000000000000080; 0x000000000000800A; 0x800000008000000A;
   0x8000000080008081; 0x8000000000008080; 0x0000000080000001; 0x8000000080008008].

(** O estado é a lista das 25 palavras, na ordem [x + 5y]. *)
Definition kstate := list Z.

Fixpoint zip_xor (l1 l2 : list Z) : list Z :=
  match l1, l2 with
  | a :: l1', b :: l2' => Z.lxor a b :: zip_xor l1' l2'
  | _, _ => []
  end.

(** Uma rodada sobre as 25 palavras nomeadas [a0 ... a24] (a palavra [(x, y)]
    é [a(x+5y)]): θ, ρ e π juntos, χ e ι. As rotações usam as potências de 2
    já calculadas ([rot]). Um estado com outro tamanho fica como está (não
    ocorre: a esponja só cria estados de 25 palavras). *)
Definition keccak_round (st : kstate) (rc : Z) : kstate :=
  match st with
  | [a0; a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11; a12; a13; a14; a15; a16; a17; a18; a19; a20; a21; a22; a23; a24] =>
      let c0 := Z.lxor (Z.lxor (Z.lxor (Z.lxor a0 a5) a10) a15) a20 in
      let c1 := Z.lxor (Z.lxor (Z.lxor (Z.lxor a1 a6) a11) a16) a21 in
      let c2 := Z.lxor (Z.lxor (Z.lxor (Z.lxor a2 a7) a12) a17) a22 in
      let c3 := Z.lxor (Z.lxor (Z.lxor (Z.lxor a3 a8) a13) a18) a23 in
      let c4 := Z.lxor (Z.lxor (Z.lxor (Z.lxor a4 a9) a14) a19) a24 in
      let d0 := Z.lxor c4 (rot 2 9223372036854775808 c1) in
      let d1 := Z.lxor c0 (rot 2 9223372036854775808 c2) in
      let d2 := Z.lxor c1 (rot 2 9223372036854775808 c3) in
      let d3 := Z.lxor c2 (rot 2 9223372036854775808 c4) in
      let d4 := Z.lxor c3 (rot 2 9223372036854775808 c0) in
      let b0 := rot 1 18446744073709551616 (Z.lxor a0 d0) in
      let b1 := rot 17592186044416 1048576 (Z.lxor a6 d1) in
      let b2 := rot 8796093022208 2097152 (Z.lxor a12 d2) in
      let b3 := rot 2097152 8796093022208 (Z.lxor a18 d3) in
      let b4 := rot 16384 1125899906842624 (Z.lxor a24 d4) in
      let b5 := rot 268435456 68719476736 (Z.lxor a3 d3) in
      let b6 := rot 1048576 17592186044416 (Z.lxor a9 d4) in
      let b7 := rot 8 2305843009213693952 (Z.lxor a10 d0) in
      let b8 := rot 35184372088832 524288 (Z.lxor a16 d1) in
      let b9 := rot 2305843009213693952 8 (Z.lxor a22 d2) in
      let b10 := rot 2 9223372036854775808 (Z.lxor a1 d1) in
      let b11 := rot 64 288230376151711744 (Z.lxor a7 d2) in
      let b12 := rot 33554432 549755813888 (Z.lxor a13 d3) in
      let b13 := rot 256 72057594037927936 (Z.lxor a19 d4) in
      let b14 := rot 262144 70368744177664 (Z.lxor a20 d0) in
      let b15 := rot 134217728 137438953472 (Z.lxor a4 d4) in
      let b16 := rot 68719476736 268435456 (Z.lxor a5 d0) in
      let b17 := rot 1024 18014398509481984 (Z.lxor a11 d1) in
      let b18 := rot 32768 562949953421312 (Z.lxor a17 d2) in
      let b19 := rot 72057594037927936 256 (Z.lxor a23 d3) in
      let b20 := rot 4611686018427387904 4 (Z.lxor a2 d2) in
      let b21 := rot 36028797018963968 512 (Z.lxor a8 d3) in
      let b22 := rot 549755813888 33554432 (Z.lxor a14 d4) in
      let b23 := rot 2199023255552 8388608 (Z.lxor a15 d0) in
      let b24 := rot 4 4611686018427387904 (Z.lxor a21 d1) in
      [ Z.lxor (Z.lxor b0 (Z.land (Z.lxor b1 mask64) b2)) rc
      ; Z.lxor b1 (Z.land (Z.lxor b2 mask64) b3)
      ; Z.lxor b2 (Z.land (Z.lxor b3 mask64) b4)
      ; Z.lxor b3 (Z.land (Z.lxor b4 mask64) b0)
      ; Z.lxor b4 (Z.land (Z.lxor b0 mask64) b1)
      ; Z.lxor b5 (Z.land (Z.lxor b6 mask64) b7)
      ; Z.lxor b6 (Z.land (Z.lxor b7 mask64) b8)
      ; Z.lxor b7 (Z.land (Z.lxor b8 mask64) b9)
      ; Z.lxor b8 (Z.land (Z.lxor b9 mask64) b5)
      ; Z.lxor b9 (Z.land (Z.lxor b5 mask64) b6)
      ; Z.lxor b10 (Z.land (Z.lxor b11 mask64) b12)
      ; Z.lxor b11 (Z.land (Z.lxor b12 mask64) b13)
      ; Z.lxor b12 (Z.land (Z.lxor b13 mask64) b14)
      ; Z.lxor b13 (Z.land (Z.lxor b14 mask64) b10)
      ; Z.lxor b14 (Z.land (Z.lxor b10 mask64) b11)
      ; Z.lxor b15 (Z.land (Z.lxor b16 mask64) b17)
      ; Z.lxor b16 (Z.land (Z.lxor b17 mask64) b18)
      ; Z.lxor b17 (Z.land (Z.lxor b18 mask64) b19)
      ; Z.lxor b18 (Z.land (Z.lxor b19 mask64) b15)
      ; Z.lxor b19 (Z.land (Z.lxor b15 mask64) b16)
      ; Z.lxor b20 (Z.land (Z.lxor b21 mask64) b22)
      ; Z.lxor b21 (Z.land (Z.lxor b22 mask64) b23)
      ; Z.lxor b22 (Z.land (Z.lxor b23 mask64) b24)
      ; Z.lxor b23 (Z.land (Z.lxor b24 mask64) b20)
      ; Z.lxor b24 (Z.land (Z.lxor b20 mask64) b21) ]
  | _ => st
  end.

Definition keccak_f (st : kstate) : kstate := fold_left keccak_round round_constants st.

(** ** Esponja *)

(** Taxa do Keccak-256: 1088 bits (136 bytes, 17 palavras). *)
Definition rate : nat := 136.

(** A palavra de 8 bytes em ordem little-endian. *)
Definition lane_of (bs : list Z) : Z := fold_right (fun b acc => b + 256 * acc) 0 bs.

Fixpoint lanes (n : nat) (bs : list Z) : list Z :=
  match n with
  | O => []
  | S n' => lane_of (firstn 8 bs) :: lanes n' (skipn 8 bs)
  end.

(** Preenchimento do Keccak original: [0x01], zeros e [0x80] no último byte
    do bloco (os dois juntos, [0x81], quando sobra um byte). *)
Definition pad (msg : list Z) : list Z :=
  let p := (rate - Nat.modulo (length msg) rate)%nat in
  match p with
  | 1%nat => msg ++ [0x81]
  | _ => msg ++ [0x01] ++ repeat 0 (p - 2) ++ [0x80]
  end.

Fixpoint absorb (n : nat) (st : kstate) (bs : list Z) : kstate :=
  match n with
  | O => st
  | S n' =>
      let blk := lanes 17 (firstn rate bs) ++ repeat 0 8 in
      absorb n' (keccak_f (zip_xor st blk)) (skipn rate bs)
  end.

(** Os [n] bytes little-endian de [z] (módulo [256^n]). *)
Fixpoint le_bytes (n : nat) (z : Z) : list Z :=
  match n with
  | O => []
  | S n' => z mod 256 :: le_bytes n' (z / 256)
  end.

(** Os [n] bytes big-endian de [z] módulo [256^n]: para [z] negativo, o
    complemento de dois. *)
Definition be_bytes (n : nat) (z : Z) : list Z := rev (le_bytes n z).

(** O número de uma sequência de bytes lida em ordem big-endian. *)
Definition be_value (bs : list Z) : Z := fold_left (fun acc b => acc * 256 + b) bs 0.

Definition keccak256 (msg : list Z) : Z :=
  let padded := pad msg in
  let st := absorb (Nat.div (length padded) rate) (repeat 0 25) padded in
  be_value (concat (map (le_bytes 8) (firstn 4 st))) mod 2 ^ 256.

Lemma keccak256_range : forall msg, 0 <= keccak256 msg < 2 ^ 256.
Proof. intros. unfold keccak256. apply Z.mod_pos_bound. lia. Qed.

(** ** Codificação dos tipos valor *)

(** A palavra de 32 bytes de [abi.encode]: inteiros sem sinal, endereços,
    contratos e enums alinhados à direita; [intN] estendido com o sinal;
    [bytesM] alinhado à esquerda [Keccak: test_encodeWords]. *)
Definition enc_word (t : ty) (v : value) : Z :=
  match t, v with
  | TBool, VBool b => if b then 1 else 0
  | TInt _, VInt z => z mod 2 ^ 256
  | TBytes m, VInt z => z * 2 ^ (8 * (32 - m))
  | _, VInt z => z
  | _, _ => 0
  end.

(** O tamanho em bytes de [abi.encodePacked]: o do tipo; [bool] e enums
    ocupam um byte [Keccak: test_packedWidths]. *)
Definition packed_size (t : ty) : nat :=
  match t with
  | TBool | TEnum _ _ => 1%nat
  | _ => Z.to_nat (bits t / 8)
  end.

Definition enc_value (packed : bool) (t : ty) (v : value) : list Z :=
  if packed then
    match v with
    | VBool b => [if b then 1 else 0]
    | VInt z => be_bytes (packed_size t) z
    | _ => []
    end
  else be_bytes 32 (enc_word t v).

Fixpoint abi_enc (packed : bool) (ts : list ty) (vs : list value) : list Z :=
  match ts, vs with
  | t :: ts', v :: vs' => enc_value packed t v ++ abi_enc packed ts' vs'
  | _, _ => []
  end.

(** O valor de [keccak256(abi.encode*(e1, ..., en))]. *)
Definition keccak_abi (packed : bool) (ts : list ty) (vs : list value) : Z :=
  keccak256 (abi_enc packed ts vs).

Lemma keccak_abi_vt : forall p ts vs,
  vtype_ok (TBytes 32) (VInt (keccak_abi p ts vs)) = true.
Proof.
  intros. unfold keccak_abi. simpl. unfold fits_uint.
  destruct (keccak256_range (abi_enc p ts vs)) as [H1 H2].
  apply andb_true_intro. split; apply Z.leb_le || apply Z.ltb_lt; lia.
Qed.

(** ** Vetores de teste

    Calculados com [cast keccak] (Foundry); os bytes de [seq_bytes n] são
    [0, 1, ..., n-1] módulo 256. *)

Definition seq_bytes (n : nat) : list Z := map (fun i => Z.of_nat i mod 256) (seq 0 n).

Example keccak_empty :
  keccak256 [] = 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470.
Proof. vm_compute. reflexivity. Qed.

Example keccak_abc :
  keccak256 [97; 98; 99] = 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45.
Proof. vm_compute. reflexivity. Qed.

Example keccak_135 :
  keccak256 (seq_bytes 135) = 0xcbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62.
Proof. vm_compute. reflexivity. Qed.

Example keccak_136 :
  keccak256 (seq_bytes 136) = 0x7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e.
Proof. vm_compute. reflexivity. Qed.

Example keccak_137 :
  keccak256 (seq_bytes 137) = 0xac73d4fae68b8453f764007c1a20ce95994187861f0c3227a3a8e99a73a3b1db.
Proof. vm_compute. reflexivity. Qed.

Example keccak_300 :
  keccak256 (seq_bytes 300) = 0xa679e749a6af300c36e7ff2255d220864eab27b382f9cfdc5aa4d13563ba36ff.
Proof. vm_compute. reflexivity. Qed.
