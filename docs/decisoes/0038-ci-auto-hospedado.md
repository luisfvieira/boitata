# ADR 0038 — CI em runners auto-hospedados do GitHub Actions

- **Status:** proposta (2026-12-12), em teste
- **Refina:** ADR 0001 (toolchain do CI)

## Contexto

Desde 2026-12-08, nenhum job do CI roda nos runners do GitHub: cada um termina em 2 s com "The job
was not started because recent account payments have failed or your spending limit needs to be
increased". O repositório fica privado, com o CI num servidor do autor (Ubuntu), e uma cópia
pública, sem CI, recebe o código e as releases.

Opções avaliadas para o servidor:

| Opção | Mudança nos workflows | Checks nos PRs | Observação |
|---|---|---|---|
| Runner auto-hospedado do GitHub Actions | `runs-on` | sim | depende da conta do GitHub |
| Forgejo Actions | pequena (mesma sintaxe) | sim, no Forgejo | o repositório privado vai para o servidor |
| Woodpecker, Concourse, Jenkins | reescrita | por plugin ou recurso | mais manutenção |
| Argo Workflows, Tekton | reescrita | por complemento | exigem Kubernetes |
| Travis CI | reescrita | sim | pago, não é auto-hospedado |

## Decisão

1. **Runner auto-hospedado do GitHub.** Os workflows continuam os mesmos, com as mesmas ações. O
   `runs-on` de cada job do `ci.yml` vem da variável do repositório `CI_RUNNER`
   (`self-hosted` para o servidor); sem ela, os jobs voltam aos runners do GitHub
   (`ubuntu-24.04`).
2. **`scripts/setup-ci-runner.sh`** prepara o servidor Ubuntu: Docker (o Rocq e o LaTeX rodam em
   contêineres), as bibliotecas do GHC, um usuário `ci-runner` no grupo `docker`, o GHC e o cabal
   do ADR 0001 no `$HOME` dele, e N runners (dois por padrão) registrados como serviços do
   systemd, com o sha256 do runner conferido.
3. **O job do Rocq devolve os arquivos ao usuário do runner** (`id -u:id -g`), em vez do usuário
   fixo dos runners do GitHub (`1001:116`).
4. **A release fica para depois.** O `release.yml` compila o binário no `ubuntu-22.04` (a glibc
   mais antiga, para o binário rodar em mais sistemas) e publica no próprio repositório. A
   publicação na cópia pública é uma decisão à parte.

## Riscos a conferir no teste

- O bloqueio de pagamento pode valer também para os runners auto-hospedados. Se valer, a
  alternativa é o Forgejo, que também espelha o `main` e as tags na cópia pública.
- Os artefatos entre jobs (`upload-artifact`, `download-artifact`) e o `actions/cache` usam o
  armazenamento do GitHub, que conta na cota da conta mesmo com runners próprios.
- O grupo `docker` equivale a root no servidor: o runner só serve repositórios privados, num
  servidor ou VM dedicado ao CI. Num repositório público, um PR de fork rodaria código no
  servidor.

## Consequências

- As versões do GHC e do cabal ficam em três lugares (o `ci.yml`, o `setup-toolchain.sh` e o
  `setup-ci-runner.sh`); o ADR 0001 manda trocar em todos.
- Com dois runners, os sete jobs rodam dois de cada vez; o servidor precisa de cerca de 4 núcleos,
  8 GB de memória e 20 GB livres.
