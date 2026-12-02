(** * Extract — extração para Haskell

    Gera [hs/solpbt-core/extracted/Extracted.hs]. O arquivo gerado não é
    versionado nem editado à mão (ADR 0002); regenere com [make -C coq]. O
    [Makefile] só acrescenta as linhas de [import] exigidas pelos
    realizadores (ADR 0006). *)

From Stdlib Require Import ZArith String List.
From SolPbt Require Import ExtrSolPbt Maps Syntax Values State Interp Typing Typecheck
  Surface Elab.

(** Expostos só para os testes dos realizadores de [ExtrSolPbt.v]. *)
Definition z_quot (a b : Z) : Z := Z.quot a b.
Definition z_rem (a b : Z) : Z := Z.rem a b.
Definition z_land (a b : Z) : Z := Z.land a b.
Definition z_lor (a b : Z) : Z := Z.lor a b.
Definition z_lxor (a b : Z) : Z := Z.lxor a b.

Extraction Language Haskell.
(* O caminho abaixo é relativo a coq/, de onde o make roda o rocq. *)
Set Warnings "-extraction-default-directory".

Extraction "../hs/solpbt-core/extracted/Extracted.hs"
  (* semântica funcional *)
  interp_tx eval_e exec_s call
  (* type checker *)
  typecheck check_contract check_fun check_var check_ctor check_event check_error type_of check_stmt
  (* elaboração (ADR 0010) *)
  elaborate elab_program elab_contract header elab_var elab_fun elab_ctor tdecls_ok resolve
  prep consts_ok const_ok xtable_of prog_ok iface_ok is_contract scope_c scoped base_name
  (* valores e estado *)
  fits_uint wrap_uint fits wrap adjust eval_binop eval_unop eval_conv conv_ok byte_at
  vtype_ok wf_ty zero_value
  default_storage read_storage getter_read getter_sig dispatch has_code
  (* testes dos realizadores *)
  z_quot z_rem z_land z_lor z_lxor.
