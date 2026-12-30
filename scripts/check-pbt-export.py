#!/usr/bin/env python3
r"""Confere no EVM os contraexemplos do motor PBT exportados como testes Foundry (F8, ADR 0023).

Os testes de tests/pbt/export são escritos pelos testes de hs/solpbt-pbt (golden; com
SOLPBT_ACCEPT=1, `cabal test solpbt-pbt` os reescreve) e reproduzem bugs plantados: cada um
precisa FALHAR, com os geradores legado e via-IR, e falhar na conferência final, com a mensagem
"boitata: ..." da propriedade violada. Os testes exportados no modo estrito também comparam cada
passo e os seus logs com o resultado do interpretador (BoitataStepDiffers, BoitataLogCountDiffers
ou BoitataLogDiffers numa diferença), e o preparo precisa dar certo; essas falhas não contam como
reprodução.

Com --root DIR, confere os testes de DIR/export, num projeto Foundry em DIR (o job "cli" do CI
usa --root tests/cli para os contraexemplos exportados pela CLI, F10, ADR 0025).

Uso: scripts/check-pbt-export.py [-v] [--root DIR]
"""

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PBT = ROOT / "tests/pbt"
BAD = ("BoitataStepDiffers", "BoitataLog", "deployment failed", "setup call failed", "setup transfer failed",
       "setUp() failed")


def run(profile, root):
    env = dict(**__import__("os").environ)
    if profile != "default":
        env["FOUNDRY_PROFILE"] = profile
    r = subprocess.run(["forge", "test", "--json"], cwd=root, env=env, capture_output=True, text=True)
    out = r.stdout.strip()
    start = out.find("{")
    if start < 0:
        sys.exit(f"erro: forge ({profile}) não produziu JSON:\n{r.stdout}\n{r.stderr}")
    return json.loads(out[start:])


def main():
    verbose = "-v" in sys.argv
    root = PBT
    if "--root" in sys.argv:
        i = sys.argv.index("--root")
        if i + 1 >= len(sys.argv):
            sys.exit("erro: --root precisa de um diretório")
        root = Path(sys.argv[i + 1]).resolve()
    files = sorted(p.name for p in (root / "export").glob("*.t.sol"))
    if not files:
        sys.exit(f"erro: {root / 'export'} está vazio")
    failures = []
    for profile in ("default", "via-ir"):
        results = run(profile, root)
        seen = set()
        for suite, data in results.items():
            path = suite.split(":")[0]
            seen.add(Path(path).name)
            for test, res in data.get("test_results", {}).items():
                status = res.get("status")
                reason = res.get("reason") or ""
                ok = status == "Failure" and reason.startswith("boitata:") and not any(b in reason for b in BAD)
                if verbose or not ok:
                    print(f"[{profile}] {suite} {test}: {status} {reason!r}")
                if not ok:
                    failures.append(f"{profile}: {suite} {test}: {status} {reason!r}")
        missing = [f for f in files if f not in seen]
        for f in missing:
            failures.append(f"{profile}: {f} não foi executado")
    n = len(files)
    if failures:
        print(f"\n{len(failures)} problemas em {n} contraexemplos exportados:")
        for f in failures:
            print("  " + f)
        sys.exit(1)
    print(f"{n} contraexemplos exportados reproduzidos no EVM (legado e via-IR)")


if __name__ == "__main__":
    main()
