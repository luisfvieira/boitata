#!/usr/bin/env bash
# Compila e empacota o binário da release do Boitatá num contêiner Ubuntu 22.04 (ADR 0041), em
# qualquer máquina com Docker. Precisa do código extraído (`make -C coq`).
#
#   GHC_VERSION=9.10.3 CABAL_VERSION=3.16.1.0 scripts/build-release.sh
#
# Escreve em dist-release/: boitata, boitata-linux-x86_64.tar.gz e o .sha256 dele. O código entra no
# contêiner só para leitura, e os arquivos saem com o dono de quem roda o script. DOCKER_ARGS
# acrescenta opções ao `docker run` (por exemplo, limites de CPU e memória).
set -euo pipefail
cd "$(dirname "$0")/.."

: "${GHC_VERSION:?defina GHC_VERSION (ADR 0001)}"
: "${CABAL_VERSION:?defina CABAL_VERSION (ADR 0001)}"
[[ -f hs/solpbt-core/extracted/Extracted.hs ]] ||
  { echo "erro: falta o código extraído; rode make -C coq" >&2; exit 1; }

image="boitata-release:ghc-$GHC_VERSION-cabal-$CABAL_VERSION"
docker build -t "$image" \
  --build-arg GHC_VERSION="$GHC_VERSION" --build-arg CABAL_VERSION="$CABAL_VERSION" ci/release

rm -rf dist-release
mkdir dist-release
read -r -a extra <<< "${DOCKER_ARGS:-}"
docker run --rm "${extra[@]}" --user "$(id -u):$(id -g)" -e HOME=/tmp/home \
  -v "$PWD:/src:ro" -v "$PWD/dist-release:/out" -w /src "$image" bash -euo pipefail -c '
    mkdir -p "$HOME"
    # fora do projeto: dentro dele, o cabal update grava em dist-newstyle/
    (cd "$HOME" && cabal update)
    flags=(--builddir=/tmp/build --disable-tests --disable-benchmarks)
    cabal build "${flags[@]}" exe:boitata
    cp "$(cabal list-bin "${flags[@]}" exe:boitata)" /out/boitata
    strip /out/boitata
    /out/boitata --version
    cd /out
    tar -czf boitata-linux-x86_64.tar.gz boitata
    sha256sum boitata-linux-x86_64.tar.gz > boitata-linux-x86_64.tar.gz.sha256
  '
ls -l dist-release
