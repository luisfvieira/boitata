(** * ExtrSolPbt — realizadores de extração do projeto

    [ExtrHaskellZInteger] mapeia [Z] para [Integer] e realiza [+], [-], [*],
    [div] e [mod], mas não as comparações nem a potência: sem os realizadores
    abaixo, o código extraído compara [Integer]s recursivamente bit a bit.

    Estes realizadores fazem parte da base de confiança (ver ADR 0002).
    Cada um precisa coincidir com a definição de [Z] no Stdlib em toda entrada,
    inclusive nos negativos. *)

From Stdlib Require Import ZArith.
From Stdlib Require Extraction.
From Stdlib Require Export ExtrHaskellBasic ExtrHaskellZInteger.

Extract Inlined Constant Z.eqb => "(Prelude.==)".
Extract Inlined Constant Z.leb => "(Prelude.<=)".
Extract Inlined Constant Z.ltb => "(Prelude.<)".

(** No Stdlib, [Z.pow x y = 0] quando [y < 0]; em Haskell, [x ^ y] dá erro. *)
Extract Constant Z.pow => "(\x y -> if y Prelude.< 0 then 0 else x Prelude.^ y)".
