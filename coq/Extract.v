(** * Extract — extração para Haskell

    Gera [hs/solpbt-core/extracted/Extracted.hs]. O arquivo gerado não é
    versionado nem editado à mão (ver ADR 0002); regenere com [make -C coq]. *)

From SolPbt Require Import ExtrSolPbt Hello.

Extraction Language Haskell.
(* O caminho abaixo é relativo a coq/, de onde o make roda o rocq. *)
Set Warnings "-extraction-default-directory".

Extraction "../hs/solpbt-core/extracted/Extracted.hs"
  uint256_modulus uint256_max in_uint256 checked_add unchecked_add.
