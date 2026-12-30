# ADR 0041 — Release compilada em contêiner, em qualquer runner

- **Status:** aceita (2026-12-29)
- **Refina:** ADR 0025 (CLI e release), ADR 0038 (CI auto-hospedado)

## Contexto

O `release.yml` compilava o binário no runner `ubuntu-22.04` do GitHub, pela glibc mais antiga
(2.35). Com o bloqueio de pagamento, esses jobs não iniciam (ADR 0038), e a VM do CI usa o Ubuntu
24.04 (glibc 2.39): um binário compilado direto nela não rodaria no 22.04.

## Decisão

1. **Compilar num contêiner Ubuntu 22.04.** `ci/release/Dockerfile` tem o GHC e o cabal do ADR 0001,
   e `scripts/build-release.sh` compila e empacota nele. O binário não depende mais do sistema do
   runner, e o mesmo script roda em qualquer máquina com Docker.
2. **`runs-on` pela variável `CI_RUNNER`**, como no `ci.yml`, também no `action-download.yml`.
3. **A release é testada antes da tag.** Um PR que muda o `release.yml`, o `Dockerfile` ou o script
   roda tudo menos a publicação, e o workflow pode ser rodado à mão numa branch. Antes, ele só era
   exercitado ao publicar uma tag.
4. **A publicação é um job à parte**, o único com permissão de escrita no repositório, e só roda
   numa tag `v*`. Ele confere o sha256 do pacote antes de publicá-lo.
5. **O `setup-ci-runner.sh` instala também o `gh`**, que os runners do GitHub já trazem, e o
   `docker-buildx`.

## Teste

A `v0.2.1` foi a primeira release publicada assim, na VM do CI, em 4 minutos (execução 52566728204).
O sha256 do pacote baixado confere, e o binário roda no Ubuntu 22.04 e no 24.04.

## Consequências

- A imagem fica no cache do Docker da VM. Nos runners do GitHub, ela é refeita a cada release.
- As dependências do cabal são recompiladas a cada release, sem cache entre execuções.
- As releases saem nos dois repositórios, a partir da v0.3.0. O privado compila e publica na tag. Em
  seguida, `main` e a tag vão para a cópia pública (`luisfvieira/boitata`), e a release de lá recebe
  os mesmos arquivos, sem compilar de novo. A Action do usuário baixa da cópia pública.
- As Actions ficam desligadas na cópia pública: o CI roda no privado. Se um dia forem ligadas, o
  runner auto-hospedado não pode ser registrado lá, porque um PR de fora rodaria código nele
  (ADR 0038).
