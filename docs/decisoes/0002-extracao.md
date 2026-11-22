# ADR 0002 — Fluxo da extração e realizadores

- **Status:** aceita (F0, 2026-11-21)

## Contexto

O código Haskell extraído do Rocq não pode ser editado à mão (CLAUDE.md). Havia duas opções:
versionar o código extraído e checar no CI que ele está atualizado, ou não versioná-lo.
Além disso, o `ExtrHaskellZInteger` do Stdlib não realiza comparações nem potência de `Z`. Sem
realizadores, o código extraído compara `Integer`s recursivamente bit a bit, o que pesa no
checkpoint de desempenho do M1.

## Decisão

1. **O código extraído não é versionado.** `make -C coq` gera
   `hs/solpbt-core/extracted/Extracted.hs`, que está no `.gitignore`. No CI, o job `coq` publica
   o diretório como artefato e o job `haskell` o baixa. Localmente, rode `make -C coq` antes do
   `cabal build`.
2. O módulo extraído se chama `Extracted` e é interno ao `solpbt-core` (`other-modules`). O
   resto do código usa apenas os wrappers `SolPbt.Core.*`.
3. Os realizadores do projeto ficam em `coq/ExtrSolPbt.v`: `Z.eqb`, `Z.leb`, `Z.ltb` e `Z.pow`.
   O realizador de `Z.pow` reproduz o caso de expoente negativo (resultado 0).

## Consequências

- Não há como o código extraído divergir do `.v`, nem como alguém editá-lo à mão por engano.
- Quem for compilar o Haskell precisa do Rocq instalado.
- Cada realizador entra na base de confiança (PLANO §3). Toda adição a `ExtrSolPbt.v` precisa de
  um comentário justificando-a e de uma propriedade no teste Haskell que compare o resultado com
  a definição em `Z`.
