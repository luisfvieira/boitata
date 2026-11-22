#!/usr/bin/env bash
# Roda os testes de semântica com os dois geradores de código do solc.
set -euo pipefail
cd "$(dirname "$0")"
echo "== gerador legado"
forge test "$@"
echo "== gerador via-IR"
FOUNDRY_PROFILE=via-ir forge test "$@"
