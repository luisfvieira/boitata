#!/usr/bin/env python3
"""Confere o corpus de programas mal tipados da EDSL (F5, ADR 0020).

Cada arquivo de `hs/solpbt-edsl/ill-typed/` é um módulo com um programa da EDSL e
um cabeçalho `-- erro: <trecho>`: o GHC precisa rejeitar o módulo com uma
mensagem que contém o trecho (as mensagens das restrições da EDSL estão em
`SolPbt.EDSL.Types`). `-- erro: nenhum` marca o controle, que precisa compilar.
Os módulos são compilados com `cabal exec -- ghc -fno-code`, contra a biblioteca
solpbt-edsl já construída (`cabal build solpbt-edsl`).
"""

import concurrent.futures
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
CORPUS = ROOT / "hs" / "solpbt-edsl" / "ill-typed"


def expected(path):
    first = path.read_text(encoding="utf-8").splitlines()[0]
    if not first.startswith("-- erro: "):
        raise SystemExit(f"{path.name}: falta o cabeçalho '-- erro: ...'")
    return first[len("-- erro: "):]


def check(path):
    want = expected(path)
    with tempfile.TemporaryDirectory() as out:
        proc = subprocess.run(
            ["cabal", "exec", "-v0", "--", "ghc", "-fno-code", "-fforce-recomp",
             "-outputdir", out, str(path)],
            cwd=ROOT, capture_output=True, text=True)
    msg = proc.stdout + proc.stderr
    if want == "nenhum":
        if proc.returncode != 0:
            return f"{path.name}: deveria compilar\n{msg}"
        return None
    if proc.returncode == 0:
        return f"{path.name}: compilou, mas deveria falhar com '{want}'"
    if want not in msg:
        return f"{path.name}: falhou sem a mensagem '{want}'\n{msg}"
    return None


def main():
    files = sorted(CORPUS.glob("*.hs"))
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        errors = [e for e in pool.map(check, files) if e]
    for e in errors:
        print(e, file=sys.stderr)
    print(f"{len(files)} programas, {len(errors)} divergências")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
