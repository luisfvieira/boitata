# ADR 0001 — Versões da toolchain

- **Status:** aceita (F0, 2026-11-21)
- **Resolve:** questão em aberto "Coq 8.x ou Rocq 9.x" (PLANO §9)

## Contexto

O plano deixou em aberto a escolha entre Coq 8.x e Rocq 9.x. O critério padrão era usar a
versão estável mais recente que fosse compatível com o QuickChick.

## Decisão

| Ferramenta | Versão | Observação |
|------------|--------|------------|
| Rocq | **9.1** (`rocq-core.9.1.1` + `rocq-stdlib`) | Mais recente instalável só com pacotes publicados (ver abaixo) |
| QuickChick | 2.2.0 | Puxa `coq-simple-io` 1.11.0 e o pacote de compatibilidade `coq.9.1.x` |
| OCaml (switch local) | 4.14.2 | Rocq 9.x exige ≥ 4.14; a mais conservadora |
| GHC | 9.10.3 | Versão "recommended" do GHCup |
| cabal | 3.16.1.0 | Versão "recommended" do GHCup |
| solc | 0.8.39 | Última 0.8.x; gerenciado pelo Foundry (`solc_version` no `foundry.toml`) |
| Foundry | canal `stable` | `foundryup --install stable` |

- No CI, o Rocq roda na imagem oficial `rocq/rocq-prover:9.1` (via `docker-coq-action`).
- Localmente, `scripts/setup-toolchain.sh` instala tudo no `$HOME`, sem sudo.
- Com o Rocq 9, os imports usam `From Stdlib Require ...` e o build usa `rocq makefile` /
  `rocq compile`.

## Consequências

- Todas as versões estão fixadas em um só lugar no CI (`env` do workflow) e no script de setup.
  Para atualizar, troque nos dois e registre aqui. O GHC e o cabal também estão em
  `scripts/setup-ci-runner.sh` (ADR 0038).
- Código Coq antigo (`From Coq Require`) precisa ser adaptado para `From Stdlib`.
- O solc não é instalado à parte: ele vem do `svm` do Foundry, que é o mesmo que o teste
  diferencial (F9) vai usar.

## Revisão (2026-11-21): de 9.3 para 9.1

A primeira versão deste ADR escolheu o Rocq 9.3 porque ele aparece na matriz de CI do
QuickChick. Na instalação, porém, o opam não encontrou solução: todas as versões publicadas do
`coq-simple-io`, dependência do QuickChick, exigem `coq < 9.2~` (a 1.11.0 é a mais recente).
O CI do QuickChick só roda no 9.3 porque usa a versão dev do `coq-simple-io` (repositório
`extra-dev`).

Pelo critério do plano (versão estável mais recente compatível com o QuickChick), a escolha é o
**Rocq 9.1.1**, com todos os pacotes publicados. Fixar o `coq-simple-io` em um commit do git para
usar o 9.3 também seria possível, mas a diferença entre 9.1 e 9.3 não importa para este projeto,
e um pin de git não compensa. Subir para o 9.3 assim que sair um `coq-simple-io` publicado com
suporte a ele.
