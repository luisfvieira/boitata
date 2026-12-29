# ADR 0038 — CI em runners auto-hospedados do GitHub Actions

- **Status:** aceita (2026-12-28)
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
5. **O `ci.yml` roda nos PRs e nos pushes ao `main`.** Antes, um push numa branch com PR aberto
   disparava duas execuções completas, uma pelo push e outra pelo PR. Uma branch sem PR não roda o
   CI.
6. **Limpeza antes de cada job** (2026-12-29). O job do Rocq troca o dono da pasta de trabalho e só o
   devolve no fim. Cancelado no meio, à mão ou por um push novo no mesmo PR, ele deixava a pasta com
   o dono errado e o contêiner rodando, e todo job seguinte falhava no checkout. Agora cada runner
   roda `scripts/ci-runner-job-started.sh` antes de cada job (`ACTIONS_RUNNER_HOOK_JOB_STARTED`): ele
   remove os contêineres que montam a pasta desse runner e devolve os arquivos ao usuário dele. O
   `setup-ci-runner.sh` o instala, também num runner já registrado.

## Teste

O runner roda numa VM (QEMU/KVM) no computador do autor, porque o servidor já tem outra carga:
Ubuntu Server 24.04, 4 vCPUs, 6 GB de memória, 4 GB de swap, 60 GB de disco e um runner. A
execução 52417046610 (2026-12-28, commit 893c032) passou nos sete jobs, um de cada vez, em 55
minutos. A coluna do GitHub é a da última execução que passou nos runners dele (47604743570).

| Job | Na VM | No GitHub |
|---|---|---|
| Rocq | 40 min 15 s | 56 min 52 s |
| Haskell | 4 min 7 s | 7 min 18 s |
| LaTeX | 4 min 33 s | 1 min 53 s |
| Teste diferencial | 2 min 33 s | 4 min 22 s |
| CLI | 1 min 39 s | 1 min 2 s |
| Solidity | 37 s | 21 s |
| Pretty-printer | 36 s | 41 s |

- O bloqueio de pagamento não vale para os runners auto-hospedados, e o Forgejo não é necessário.
- Quase todo o tempo do Rocq é do QuickChick, que usa um núcleo só: mais vCPUs não o aceleram.
- Durante a execução, o disco da VM chegou a pelo menos 17 GB usados, com o sistema.

## Riscos

- Os artefatos entre jobs (`upload-artifact`, `download-artifact`) e o `actions/cache` usam o
  armazenamento do GitHub, que conta na cota da conta mesmo com runners próprios.
- O grupo `docker` equivale a root na máquina: o runner só serve repositórios privados, num
  servidor ou VM dedicado ao CI. Num repositório público, um PR de fork rodaria código nela.

## Consequências

- As versões do GHC e do cabal ficam em três lugares (o `ci.yml`, o `setup-toolchain.sh` e o
  `setup-ci-runner.sh`); o ADR 0001 manda trocar em todos.
- O CI depende de a VM estar ligada; com ela desligada, os jobs esperam na fila.
- Com um runner, os jobs rodam um de cada vez. Um segundo runner (`--runners 2`) pede mais memória
  na VM, o que não foi testado.
- O `release.yml` e o `action-download.yml` continuam nos runners do GitHub: enquanto durar o
  bloqueio, eles não rodam. O ADR 0041 muda isso.
