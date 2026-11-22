# ADR 0001 — Versões da toolchain

- **Status:** aceita (F0, 2026-11-21)
- **Resolve:** questão em aberto "Coq 8.x ou Rocq 9.x" (PLANO §9)

## Contexto

O plano deixou em aberto a escolha entre Coq 8.x e Rocq 9.x. O critério padrão era usar a
versão estável mais recente que fosse compatível com o QuickChick.

## Decisão

| Ferramenta | Versão | Observação |
|------------|--------|------------|
| Rocq | **9.3** (`rocq-core.9.3.0` + `rocq-stdlib`) | Mais recente; está na matriz de CI do QuickChick (`rocq/rocq-prover:9.3`) |
| QuickChick | 2.2.0 | Puxa o pacote de compatibilidade `coq.9.3.0` |
| OCaml (switch local) | 4.14.2 | Exigido pelo Rocq 9.3 (≥ 4.14); a mais conservadora |
| GHC | 9.10.3 | Versão "recommended" do GHCup |
| cabal | 3.16.1.0 | Versão "recommended" do GHCup |
| solc | 0.8.39 | Última 0.8.x; gerenciado pelo Foundry (`solc_version` no `foundry.toml`) |
| Foundry | canal `stable` | `foundryup --install stable` |

- No CI, o Rocq roda na imagem oficial `rocq/rocq-prover:9.3` (via `docker-coq-action`).
- Localmente, `scripts/setup-toolchain.sh` instala tudo no `$HOME`, sem sudo.
- Com o Rocq 9, os imports usam `From Stdlib Require ...` e o build usa `rocq makefile` /
  `rocq compile`.

## Consequências

- Todas as versões estão fixadas em um só lugar no CI (`env` do workflow) e no script de setup.
  Para atualizar, troque nos dois e registre aqui.
- Código Coq antigo (`From Coq Require`) precisa ser adaptado para `From Stdlib`.
- O solc não é instalado à parte: ele vem do `svm` do Foundry, que é o mesmo que o teste
  diferencial (F9) vai usar.
