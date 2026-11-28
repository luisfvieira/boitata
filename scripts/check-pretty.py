#!/usr/bin/env python3
r"""Confere no solc o Solidity impresso pelo pretty-printer (F6, ADR 0021).

  * os arquivos golden (hs/solpbt-syntax/test/golden: os exemplos da EDSL impressos) e os
    contratos aleatórios da EDSL impressos (pretty-gen) compilam com o solc 0.8.39, com os
    geradores legado e via-IR;
  * os testes dos exemplos no EVM (tests/semantica/test/Examples*.t.sol) passam contra os
    exemplos impressos, nos dois geradores: os arquivos golden substituem os de examples/
    pelo remapeamento examples/ do Foundry.

Que a saída do pretty-printer é igual aos arquivos golden é conferido por
`cabal test solpbt-syntax`.

Uso: scripts/check-pretty.py [--generated DIR | -n N] [--solc CAMINHO] [--no-forge]
  --generated DIR  usa os contratos já impressos em DIR (o CI os gera no job Haskell);
  -n N             senão, gera N contratos com `cabal run pretty-gen` (padrão 300).
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GOLDEN = ROOT / "hs/solpbt-syntax/test/golden"
EXAMPLES = ROOT / "examples"
SEMANTICA = ROOT / "tests/semantica"
SOLC_VERSION = "0.8.39"


def find_solc(explicit):
    candidates = [explicit, os.environ.get("SOLC"), shutil.which("solc"),
                  f"~/.svm/{SOLC_VERSION}/solc-{SOLC_VERSION}",
                  f"~/.local/share/svm/{SOLC_VERSION}/solc-{SOLC_VERSION}"]
    for c in candidates:
        if not c:
            continue
        p = os.path.expanduser(c)
        if os.path.isfile(p) and os.access(p, os.X_OK):
            out = subprocess.run([p, "--version"], capture_output=True, text=True).stdout
            if SOLC_VERSION in out:
                return p
    sys.exit(f"erro: solc {SOLC_VERSION} não encontrado (use --solc, $SOLC, ou rode "
             f"`forge build` em ci/smoke para o svm baixá-lo)")


def compile_errors(solc, path, via_ir):
    cmd = [solc, "--bin", str(path)] + (["--via-ir"] if via_ir else [])
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0 or re.search(r"^\w*Error:", r.stderr, re.M):
        return f"{path} ({'via-IR' if via_ir else 'legado'}):\n{r.stderr}"
    return None


def generate(n, out):
    subprocess.run(["cabal", "run", "-v0", "pretty-gen", "--", str(out), str(n)],
                   cwd=ROOT, check=True)


def forge_examples(overlay):
    """Os testes dos exemplos contra os exemplos impressos, nos dois geradores."""
    rel = os.path.relpath(overlay, SEMANTICA)
    ok = True
    for profile in ("default", "via-ir"):
        env = dict(os.environ, FOUNDRY_PROFILE=profile,
                   FOUNDRY_REMAPPINGS=f"examples/={rel}/",
                   FOUNDRY_OUT=f"out-pretty-{profile}",
                   FOUNDRY_CACHE_PATH=f"cache-pretty-{profile}")
        r = subprocess.run(["forge", "test", "--match-path", "test/Examples*"],
                           cwd=SEMANTICA, env=env, capture_output=True, text=True)
        summary = [l for l in r.stdout.splitlines() if l.startswith("Ran ") and "suites" in l]
        print(f"forge ({profile}): " + (summary[-1] if summary else "sem resumo"))
        if r.returncode != 0:
            print(r.stdout[-4000:], r.stderr[-4000:], sep="\n")
            ok = False
    return ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--generated")
    ap.add_argument("-n", type=int, default=300)
    ap.add_argument("--solc")
    ap.add_argument("--no-forge", action="store_true")
    args = ap.parse_args()
    solc = find_solc(args.solc)

    with tempfile.TemporaryDirectory() as tmp:
        gen_dir = Path(args.generated) if args.generated else Path(tmp) / "gen"
        if not args.generated:
            generate(args.n, gen_dir)
        golden = sorted(GOLDEN.glob("*.sol"))
        generated = sorted(gen_dir.glob("*.sol"))
        if not golden or not generated:
            sys.exit("erro: nenhum arquivo golden ou gerado")
        jobs = [(p, ir) for p in golden + generated for ir in (False, True)]
        with ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as pool:
            errs = [e for e in pool.map(lambda j: compile_errors(solc, *j), jobs) if e]
        for e in errs:
            print("FALHA", e)
        print(f"{len(golden)} golden, {len(generated)} gerados, {len(errs)} falhas "
              f"(solc {SOLC_VERSION}, legado e via-IR)")

        forge_ok = True
        if not args.no_forge:
            # O overlay fica dentro de tests/semantica (allow_paths do Foundry).
            overlay = Path(tempfile.mkdtemp(prefix="pretty-overlay-", dir=SEMANTICA))
            try:
                for f in EXAMPLES.glob("*.sol"):
                    shutil.copy(f, overlay)
                for f in golden:
                    shutil.copy(f, overlay)
                forge_ok = forge_examples(overlay)
            finally:
                shutil.rmtree(overlay)
                for d in SEMANTICA.glob("*-pretty-*"):
                    shutil.rmtree(d, ignore_errors=True)
    sys.exit(1 if errs or not forge_ok else 0)


if __name__ == "__main__":
    main()
