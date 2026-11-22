(** Teste QuickChick de fumaça: valida que o QuickChick está instalado e
    funcionando sobre os módulos do projeto. Rodado por [make -C coq qc]. *)

From QuickChick Require Import QuickChick.
From Stdlib Require Import ZArith.
From SolPbt Require Import Hello.
Open Scope Z_scope.

(** Conjectura: sem overflow, a soma unchecked coincide com a checked. *)
Definition prop_unchecked_agrees (a b : Z) : bool :=
  match checked_add (Z.abs a) (Z.abs b) with
  | Some r => r =? unchecked_add (Z.abs a) (Z.abs b)
  | None => true
  end.

QuickChick prop_unchecked_agrees.
