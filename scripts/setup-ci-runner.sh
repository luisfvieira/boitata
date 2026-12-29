#!/usr/bin/env bash
# Prepara um servidor Ubuntu para rodar o CI do solpbt com runners auto-hospedados do GitHub
# Actions (ADR 0038). Roda como root, no servidor; rodar de novo atualiza os pacotes e pula os
# runners já registrados (com --runners maior, acrescenta os que faltam). Precisa do
# ci-runner-job-started.sh na mesma pasta. O --token só é necessário para registrar um runner.
#
#   sudo scripts/setup-ci-runner.sh --url https://github.com/DONO/REPO --token TOKEN [--runners N]
#
# O TOKEN de registro vale uma hora e serve para os N runners. Ele sai de Settings → Actions →
# Runners → New self-hosted runner, ou de:
#   gh api -X POST repos/DONO/REPO/actions/runners/registration-token --jq .token
#
# O que o script faz:
#   - instala Docker (os jobs do Rocq e do LaTeX e a compilação da release rodam em contêineres), o
#     gh (publica a release) e as bibliotecas que o GHC precisa;
#   - cria o usuário CI_USER, no grupo docker (equivale a root no servidor: use um servidor ou
#     uma VM só para o CI e só com repositórios privados);
#   - instala GHCup, GHC e cabal no $HOME desse usuário (as versões do ADR 0001), para que o
#     haskell-actions/setup os encontre sem baixar de novo;
#   - baixa o runner do GitHub Actions, confere o sha256 publicado na release e registra N
#     runners (N jobs em paralelo), cada um como um serviço do systemd;
#   - instala a limpeza que cada runner faz antes de cada job (ci-runner-job-started.sh).
set -euo pipefail

GHC_VERSION=9.10.3
CABAL_VERSION=3.16.1.0
CI_USER=ci-runner
RUNNERS=2
LABELS=solpbt
URL=""
TOKEN=""

usage() { sed -n '2,11p' "$0" | sed 's/^# \{0,1\}//'; exit "${1:-0}"; }

while (( $# )); do
  case "$1" in
    --url) URL=$2; shift 2 ;;
    --token) TOKEN=$2; shift 2 ;;
    --runners) RUNNERS=$2; shift 2 ;;
    --user) CI_USER=$2; shift 2 ;;
    -h|--help) usage 0 ;;
    *) echo "erro: argumento desconhecido: $1" >&2; usage 1 ;;
  esac
done

[[ -n "$URL" ]] || { echo "erro: --url é obrigatório" >&2; usage 1; }
[[ "$RUNNERS" =~ ^[1-9][0-9]*$ ]] || { echo "erro: --runners precisa ser um inteiro positivo" >&2; exit 1; }
(( EUID == 0 )) || { echo "erro: rode como root (sudo)" >&2; exit 1; }
grep -q '^ID=ubuntu' /etc/os-release || { echo "erro: o script é para Ubuntu" >&2; exit 1; }
[[ "$(uname -m)" == x86_64 ]] || { echo "erro: o runner e o binário da release são x86_64" >&2; exit 1; }

HOOK_SOURCE="$(cd "$(dirname "$0")" && pwd)/ci-runner-job-started.sh"
[[ -f "$HOOK_SOURCE" ]] || { echo "erro: falta $HOOK_SOURCE" >&2; exit 1; }
if [[ -z "$TOKEN" ]]; then
  home=$(getent passwd "$CI_USER" | cut -d: -f6) || true
  for i in $(seq 1 "$RUNNERS"); do
    [[ -n "$home" && -f "$home/runner-$i/.runner" ]] ||
      { echo "erro: o runner $i ainda não está registrado; dê o --token" >&2; exit 1; }
  done
fi
# Reiniciar o serviço de um runner interromperia o job dele.
if pgrep -u "$CI_USER" -f 'bin/Runner\.Worker' >/dev/null 2>&1; then
  echo "erro: há um job rodando num runner; espere ele terminar" >&2; exit 1
fi

echo "== pacotes"
export DEBIAN_FRONTEND=noninteractive
apt-get update -q
apt-get install -y -q \
  git curl ca-certificates python3 xz-utils unzip tar \
  build-essential pkg-config libffi-dev libgmp-dev libncurses-dev zlib1g-dev \
  docker.io docker-buildx gh
systemctl enable --now docker

echo "== usuário $CI_USER"
if ! id "$CI_USER" >/dev/null 2>&1; then
  useradd --create-home --shell /bin/bash "$CI_USER"
fi
usermod -aG docker "$CI_USER"
HOME_DIR=$(getent passwd "$CI_USER" | cut -d: -f6)

echo "== GHCup, GHC $GHC_VERSION e cabal $CABAL_VERSION"
sudo -u "$CI_USER" -H bash -euo pipefail -c "
  if [[ ! -x \$HOME/.ghcup/bin/ghcup ]]; then
    curl --proto '=https' --tlsv1.2 -sSf https://get-ghcup.haskell.org |
      BOOTSTRAP_HASKELL_NONINTERACTIVE=1 BOOTSTRAP_HASKELL_MINIMAL=1 sh
  fi
  export PATH=\$HOME/.ghcup/bin:\$PATH
  ghcup install ghc $GHC_VERSION --set
  ghcup install cabal $CABAL_VERSION --set
"

echo "== runner do GitHub Actions"
release=$(curl -fsSL https://api.github.com/repos/actions/runner/releases/latest)
version=$(python3 -c 'import json,sys; print(json.load(sys.stdin)["tag_name"].lstrip("v"))' <<<"$release")
sha=$(python3 -c '
import json, re, sys
body = json.load(sys.stdin)["body"]
m = re.search(r"<!-- BEGIN SHA linux-x64 -->([0-9a-f]{64})<!-- END SHA linux-x64 -->", body)
print(m.group(1) if m else "")' <<<"$release")
[[ -n "$sha" ]] || { echo "erro: sha256 do runner $version não encontrado na release" >&2; exit 1; }
tarball="$HOME_DIR/actions-runner-linux-x64-$version.tar.gz"
if [[ ! -f "$tarball" ]]; then
  sudo -u "$CI_USER" curl -fsSL --retry 3 -o "$tarball" \
    "https://github.com/actions/runner/releases/download/v$version/actions-runner-linux-x64-$version.tar.gz"
fi
echo "$sha  $tarball" | sha256sum --check --status ||
  { echo "erro: sha256 do runner não confere" >&2; rm -f "$tarball"; exit 1; }

echo "== limpeza antes de cada job"
HOOK="$HOME_DIR/job-started.sh"
install -o root -g root -m 755 "$HOOK_SOURCE" "$HOOK"
docker pull -q ubuntu:24.04

# Aponta o runner da pasta $1 para a limpeza. O runner lê o .env ao iniciar.
set_hook() {
  sudo -u "$CI_USER" bash -euo pipefail -c "
    cd '$1'
    touch .env
    sed -i '/^ACTIONS_RUNNER_HOOK_JOB_STARTED=/d' .env
    echo 'ACTIONS_RUNNER_HOOK_JOB_STARTED=$HOOK' >> .env
  "
}

for i in $(seq 1 "$RUNNERS"); do
  dir="$HOME_DIR/runner-$i"
  name="$(hostname)-$i"
  echo "== runner $name em $dir"
  if [[ -f "$dir/.runner" ]]; then
    echo "já registrado; para registrar de novo, rode '$dir/config.sh remove' e apague $dir"
    set_hook "$dir"
    (cd "$dir" && ./svc.sh stop && ./svc.sh start)
    continue
  fi
  sudo -u "$CI_USER" mkdir -p "$dir"
  sudo -u "$CI_USER" tar -xzf "$tarball" -C "$dir"
  "$dir/bin/installdependencies.sh" >/dev/null
  sudo -u "$CI_USER" -H bash -euo pipefail -c "
    cd '$dir'
    ./config.sh --unattended --replace --url '$URL' --token '$TOKEN' \
      --name '$name' --labels '$LABELS' --work _work
    # o serviço usa o PATH deste arquivo: GHCup na frente
    echo \"\$HOME/.ghcup/bin:\$(cat .path 2>/dev/null || echo \$PATH)\" > .path
  "
  set_hook "$dir"
  (cd "$dir" && ./svc.sh install "$CI_USER" && ./svc.sh start)
done

cat <<EOF

Pronto: $RUNNERS runner(s) registrados em $URL, com os rótulos self-hosted, Linux, X64 e $LABELS.
Para o CI usar os runners, defina a variável do repositório (na sua máquina):
  gh variable set CI_RUNNER --body self-hosted --repo ${URL#https://github.com/}
Para voltar aos runners do GitHub:
  gh variable delete CI_RUNNER --repo ${URL#https://github.com/}
EOF
