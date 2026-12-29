#!/usr/bin/env bash
# Limpeza antes de cada job num runner auto-hospedado (ADR 0038). O setup-ci-runner.sh o instala
# como ACTIONS_RUNNER_HOOK_JOB_STARTED, e o runner o roda com o seu usuário, antes do checkout.
#
# O job do Rocq troca o dono da pasta de trabalho e só o devolve no fim. Cancelado no meio, ele
# deixa a pasta com o dono errado e o contêiner rodando, e todo job seguinte falha no checkout.
# Este script remove os contêineres que montam a pasta deste runner (os dos outros runners ficam)
# e devolve os arquivos ao usuário dele.
set -euo pipefail

IMAGE=ubuntu:24.04  # só para o chown como root; o setup-ci-runner.sh a baixa
work=$(dirname "${RUNNER_TEMP:?RUNNER_TEMP não definido: rode como gancho do runner}")
[[ "$(basename "$work")" == _work ]] || { echo "erro: pasta de trabalho inesperada: $work" >&2; exit 1; }

for id in $(docker ps -aq); do
  # um contêiner --rm pode sumir entre o ps e o inspect
  mounts=$(docker inspect --format '{{range .Mounts}}{{println .Source}}{{end}}' "$id" 2>/dev/null) || continue
  if grep -qE "^$work(/|\$)" <<<"$mounts"; then
    echo "removendo o contêiner $id, de um job anterior"
    docker rm -f "$id" >/dev/null || true
  fi
done

# O find também falha se não consegue entrar numa pasta de outro dono: na dúvida, corrige.
if ! foreign=$(find "$work" ! -user "$(id -u)" -print -quit 2>/dev/null) || [[ -n "$foreign" ]]; then
  echo "devolvendo $work ao usuário $(id -un)"
  docker run --rm --network none -v "$work:/work" "$IMAGE" chown -R "$(id -u):$(id -g)" /work
fi
