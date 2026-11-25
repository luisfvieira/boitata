(** * ExtrSolPbt — realizadores de extração do projeto

    [ExtrHaskellZInteger] mapeia [Z] para [Integer] e realiza [+], [-], [*],
    [div] e [mod], mas não as comparações, a potência, [quot], [rem] e as
    operações bit a bit: sem os
    realizadores abaixo, o código extraído calcula com [Integer]s
    recursivamente, bit a bit.

    Estes realizadores fazem parte da base de confiança (ver ADR 0002 e
    ADR 0006). Cada um precisa coincidir com a definição em Coq em toda
    entrada, inclusive nos negativos, e tem uma propriedade correspondente
    no teste Haskell ([hs/solpbt-core/test]). *)

From Stdlib Require Import ZArith String.
From Stdlib Require Extraction.
From Stdlib Require Export ExtrHaskellBasic ExtrHaskellNatInteger ExtrHaskellZInteger
  ExtrHaskellString.
From SolPbt Require Import Maps.

Extract Inlined Constant Z.eqb => "(Prelude.==)".
Extract Inlined Constant Z.leb => "(Prelude.<=)".
Extract Inlined Constant Z.ltb => "(Prelude.<)".

(** No Stdlib, [Z.pow x y = 0] quando [y < 0]; em Haskell, [x ^ y] dá erro. *)
Extract Constant Z.pow => "(\x y -> if y Prelude.< 0 then 0 else x Prelude.^ y)".

(** [Z.land], [Z.lor] e [Z.lxor] operam em complemento de dois de precisão
    infinita, como [.&.], [.|.] e [xor] do [Data.Bits] sobre [Integer]
    (inclusive nos negativos). Sem eles, a extração percorre os bits um a um. *)
Extract Inlined Constant Z.land => "(Data.Bits..&.)".
Extract Inlined Constant Z.lor => "(Data.Bits..|.)".
Extract Inlined Constant Z.lxor => "Data.Bits.xor".

(** [Z.quot] trunca em direção a zero, como [quot] do Haskell; o Stdlib define
    [Z.quot x 0 = 0] e [Z.rem x 0 = x], e o Haskell dá erro na divisão por
    zero. *)
Extract Constant Z.quot => "(\n m -> if m Prelude.== 0 then 0 else Prelude.quot n m)".
Extract Constant Z.rem => "(\n m -> if m Prelude.== 0 then n else Prelude.rem n m)".

(** [nat] e [Z] são [Integer] na extração: [Z.of_nat] é a identidade, e
    [Z.to_nat] leva os negativos a 0. Sem estes realizadores, as duas
    conversões percorrem o número em unário (o fuel e os comprimentos de
    arrays em memória passam por elas, ADR 0012). *)
Extract Constant Z.of_nat => "(\n -> n)".
Extract Constant Z.to_nat => "(\z -> if z Prelude.< 0 then 0 else z)".

(** Mapas finitos ([Maps.v]): listas de associação em Coq, [Data.Map.Strict]
    no código extraído. As operações têm a mesma semântica observável por
    [get], que é a única forma de acesso (ver a disciplina em [Maps.v]).
    O [Makefile] acrescenta ao arquivo extraído o [import] de
    [Data.Map.Strict], que a extração não sabe gerar. *)
Extract Constant ZMap.t "a" => "Data.Map.Strict.Map Prelude.Integer a".
Extract Inlined Constant ZMap.empty => "Data.Map.Strict.empty".
Extract Inlined Constant ZMap.get => "(\m k -> Data.Map.Strict.lookup k m)".
Extract Inlined Constant ZMap.set => "(\m k v -> Data.Map.Strict.insert k v m)".
Extract Inlined Constant ZMap.mapi => "Data.Map.Strict.mapMaybeWithKey".
(** [mapi_aux] só existe para definir [mapi] sobre listas; a extração o gera
    como dependência, mas o código extraído nunca o chama. *)
Extract Constant ZMap.mapi_aux =>
  "(\_ _ _ -> Prelude.error ""ZMap.mapi_aux: use ZMap.mapi"")".
Extract Inlined Constant ZMap.union => "Data.Map.Strict.union".
Extract Constant ZMap.sum =>
  "(\f m -> Data.Map.Strict.foldrWithKey (\k v acc -> f k v Prelude.+ acc) 0 m)".

Extract Constant SMap.t "a" => "Data.Map.Strict.Map Prelude.String a".
Extract Inlined Constant SMap.empty => "Data.Map.Strict.empty".
Extract Inlined Constant SMap.get => "(\m k -> Data.Map.Strict.lookup k m)".
Extract Inlined Constant SMap.set => "(\m k v -> Data.Map.Strict.insert k v m)".
Extract Inlined Constant SMap.restrict => "Data.Map.Strict.intersection".
