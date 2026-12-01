#!/usr/bin/env bash
# Instala a toolchain do solpbt no diretório do usuário (sem sudo).
# Versões: docs/decisoes/0001-toolchain.md. Espaço necessário: ~6 GB.
#
#   scripts/setup-toolchain.sh            instala tudo
#   scripts/setup-toolchain.sh haskell    só GHCup/GHC/cabal
#   scripts/setup-toolchain.sh rocq       só opam/Rocq/QuickChick
#   scripts/setup-toolchain.sh solidity   só Foundry (solc vem via forge)
#   scripts/setup-toolchain.sh experiments  Echidna, Medusa, crytic-compile e Slither (F11c,
#                                         ADR 0029; fora de "all", ~200 MB)
set -euo pipefail

GHC_VERSION=9.10.3
CABAL_VERSION=3.16.1.0
OCAML_VERSION=4.14.2
ROCQ_VERSION=9.1.1
QUICKCHICK_VERSION=2.2.0
OPAM_SWITCH=solpbt
ECHIDNA_VERSION=2.4.0
MEDUSA_VERSION=1.5.1
CRYTIC_COMPILE_VERSION=0.4.2
SLITHER_VERSION=0.11.6
SOLC_VERSION=0.8.39

BIN="$HOME/.local/bin"
mkdir -p "$BIN"

need_space() {
  local avail_gb
  avail_gb=$(df -BG --output=avail "$HOME" | tail -1 | tr -dc '0-9')
  if (( avail_gb < $1 )); then
    echo "erro: $2 precisa de ~$1 GB livres em \$HOME; há ${avail_gb} GB." >&2
    exit 1
  fi
}

setup_haskell() {
  need_space 4 "GHC + cabal"
  if ! command -v ghcup >/dev/null; then
    curl --proto '=https' --tlsv1.2 -sSf https://get-ghcup.haskell.org |
      BOOTSTRAP_HASKELL_NONINTERACTIVE=1 BOOTSTRAP_HASKELL_MINIMAL=1 sh
  fi
  export PATH="$HOME/.ghcup/bin:$PATH"
  ghcup install ghc "$GHC_VERSION" --set
  ghcup install cabal "$CABAL_VERSION" --set
  cabal update
}

setup_rocq() {
  need_space 3 "opam + Rocq + QuickChick"
  if ! command -v opam >/dev/null; then
    # instalador oficial, só baixa o binário; colocamos em ~/.local/bin
    local tmp; tmp=$(mktemp -d)
    (cd "$tmp" && bash <(curl -fsSL https://opam.ocaml.org/install.sh) --download-only)
    install -m 755 "$tmp"/opam-* "$BIN/opam"
    rm -rf "$tmp"
    export PATH="$BIN:$PATH"
  fi
  [ -d "$HOME/.opam" ] || opam init -y --bare --no-setup
  if ! opam switch list -s | grep -qx "$OPAM_SWITCH"; then
    opam switch create "$OPAM_SWITCH" "ocaml-base-compiler.$OCAML_VERSION" -y
  fi
  eval "$(opam env --switch="$OPAM_SWITCH" --set-switch)"
  opam repo add rocq-released https://rocq-prover.org/opam/released --this-switch 2>/dev/null || true
  opam install -y "rocq-core.$ROCQ_VERSION" rocq-stdlib "coq-quickchick.$QUICKCHICK_VERSION"
  echo "Ative o switch com: eval \$(opam env --switch=$OPAM_SWITCH)"
}

setup_solidity() {
  need_space 1 "Foundry"
  if ! command -v foundryup >/dev/null && [ ! -x "$HOME/.foundry/bin/foundryup" ]; then
    curl -fsSL https://foundry.paradigm.xyz | bash
  fi
  "$HOME/.foundry/bin/foundryup" --install stable
  # forge baixa o solc fixado em ci/smoke/foundry.toml no primeiro build
  (cd "$(dirname "$0")/../ci/smoke" && "$HOME/.foundry/bin/forge" test)
}

# As ferramentas comparadas na F11c (ADR 0029). O Echidna e o Medusa compilam com o crytic-compile
# e usam o Slither, num venv próprio; o solc é o que o forge baixou (svm).
setup_experiments() {
  need_space 1 "Echidna + Medusa + Slither"
  local tmp; tmp=$(mktemp -d)
  curl -fsSL -o "$tmp/echidna.tar.gz" \
    "https://github.com/crytic/echidna/releases/download/v$ECHIDNA_VERSION/echidna-$ECHIDNA_VERSION-x86_64-linux.tar.gz"
  curl -fsSL -o "$tmp/medusa.tar.gz" \
    "https://github.com/crytic/medusa/releases/download/v$MEDUSA_VERSION/medusa-linux-x64.tar.gz"
  tar -xzf "$tmp/echidna.tar.gz" -C "$tmp" && install -m 755 "$tmp/echidna" "$BIN/echidna"
  tar -xzf "$tmp/medusa.tar.gz" -C "$tmp" && install -m 755 "$tmp/medusa" "$BIN/medusa"
  rm -rf "$tmp"
  local venv="$HOME/.local/share/solpbt-crytic"
  python3 -m venv "$venv"
  "$venv/bin/pip" install -q --no-cache-dir "crytic-compile==$CRYTIC_COMPILE_VERSION" "slither-analyzer==$SLITHER_VERSION"
  ln -sf "$venv/bin/crytic-compile" "$BIN/crytic-compile"
  ln -sf "$venv/bin/slither" "$BIN/slither"
  local solc="$HOME/.local/share/svm/$SOLC_VERSION/solc-$SOLC_VERSION"
  if [ -x "$solc" ] && ! command -v solc >/dev/null; then ln -sf "$solc" "$BIN/solc"; fi
  export PATH="$BIN:$PATH"
  echidna --version && medusa --version && crytic-compile --version && slither --version
}

case "${1:-all}" in
  haskell)  setup_haskell ;;
  rocq)     setup_rocq ;;
  solidity) setup_solidity ;;
  experiments) setup_experiments ;;
  all)      setup_haskell; setup_rocq; setup_solidity ;;
  *) echo "uso: $0 [haskell|rocq|solidity|experiments|all]" >&2; exit 2 ;;
esac
