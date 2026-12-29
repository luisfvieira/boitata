#!/usr/bin/env python3
r"""Teste diferencial do interpretador contra o solc e o EVM (F9, ADR 0024).

Cada caso é um teste Foundry escrito por `difftest-gen` (hs/solpbt-difftest): um programa
MiniSol (um contrato aleatório da EDSL ou um exemplo de examples/), implantado por um roteiro,
e uma sequência aleatória de passos executada no interpretador extraído. O teste refaz a
sequência no EVM e compara, a cada passo, o sucesso, os dados de retorno ou de revert e os logs
com os do interpretador; no fim, compara os saldos e os getters. Um teste que falha é uma
divergência entre a semântica (ou a extração, o pretty-printer, a exportação) e o Solidity
real. Os testes rodam com os geradores legado e via-IR.

Os geradores não evitam por construção três diferenças deliberadas do modelo (especificação,
"O que o modelo não cobre"): os contratos pré-compilados (0x01 a 0x11), que o MiniSol trata como
contas sem código; o gás; e os dados de revert quando mais de uma parte de um grupo não ordenado
falharia, em que o gerador legado pode relatar outra falha. Um caso que falha é listado como
"fora do modelo", com o motivo, e não conta como divergência, se: no gerador legado, o passo
devia reverter e reverteu, com outros dados; ou, reexecutado com rastreamento (-vvvv), o rastro
mostra uma chamada a um pré-compilado (PRECOMPILES::) ou um OutOfGas.

Uso: scripts/check-difftest.py [--cases DIR | -n N] [--seed S] [--examples-n K] [--steps K]
                               [--batch B] [--keep DIR]
  --cases DIR      usa os casos já escritos em DIR (o CI os gera no job Haskell);
  -n N             senão, gera N programas aleatórios (padrão 300) e K sequências de cada
                   exemplo (--examples-n, padrão 10) com `cabal run difftest-gen`;
  --seed S         semente da geração (padrão 0);
  --batch B        casos por projeto Foundry (padrão 200);
  --keep DIR       guarda em DIR os casos que divergiram.
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FOUNDRY_TOML = """[profile.default]
src = "test"
test = "test"
out = "out"
cache_path = "cache"
solc = "0.8.39"

[profile.via-ir]
src = "test"
test = "test"
out = "out-via-ir"
cache_path = "cache-via-ir"
solc = "0.8.39"
via_ir = true
"""


def generate(out, n, seed, examples_n, steps):
    cmd = ["cabal", "run", "-v0", "difftest-gen", "--", str(out), str(n), str(seed),
           "--steps", str(steps)]
    if examples_n > 0:
        cmd += ["--examples", "examples", str(examples_n)]
    subprocess.run(cmd, cwd=ROOT, check=True)


def manifest(cases):
    info = {}
    m = cases / "manifest.tsv"
    if m.exists():
        for line in m.read_text().splitlines():
            name, origin, steps = line.split("\t")
            info[name] = (origin, int(steps))
    return info


def run_batch(project, profile):
    """Os resultados de `forge test --json` de um projeto: {arquivo: (status, motivo)}. Um caso
    que não compila (o solc rejeita um programa que o MiniSol aceita) sai do projeto e volta como
    ("não compila", erro); os demais rodam."""
    env = dict(os.environ, FOUNDRY_PROFILE=profile)
    results = {}
    while True:
        r = subprocess.run(["forge", "test", "--json"], cwd=project, env=env,
                           capture_output=True, text=True)
        try:
            data = json.loads(r.stdout)
            break
        except json.JSONDecodeError:
            out = r.stdout + r.stderr
            errors = re.findall(r"^(\w*Error \(\d+\):[^\n]*)\n\s*--> test/([^:]+\.t\.sol):", out, re.M)
            bad = sorted(set(f for _, f in errors))
            if not bad:
                print(out[-4000:])
                sys.exit(f"erro: forge não produziu JSON ({profile}, {project})")
            for b in bad:
                results[b] = ("não compila", next(m for m, f in errors if f == b))
                (project / "test" / b).unlink()
    for suite, body in data.items():
        fname = Path(suite.split(":")[0]).name
        for test, res in body.get("test_results", {}).items():
            results[fname] = (res.get("status"), res.get("reason") or "")
    return results


def classify(project, profile, fname, reason):
    """O motivo de uma falha fora do modelo, ou None."""
    env = dict(os.environ, FOUNDRY_PROFILE=profile)
    r = subprocess.run(["forge", "test", "--match-path", f"test/{fname}", "-vvvv"], cwd=project,
                       env=env, capture_output=True, text=True)
    if "PRECOMPILES::" in r.stdout:
        return "chamada a um pré-compilado"
    if "OutOfGas" in r.stdout:
        return "gás esgotado"
    # Dados de revert com várias falhas: o interpretador e o EVM revertem no mesmo passo, com
    # dados (Panic, Error ou erro customizado), mas o gerador legado relata outra falha.
    m = re.match(r"BoitataStepDiffers\((\d+), false, 0x[0-9a-f]{8}", reason)
    if profile == "default" and m:
        text = (project / "test" / fname).read_text()
        if f"_check({m.group(1)}, ok, ret, false, " in text:
            return "o gerador legado relata outra das falhas de um grupo não ordenado"
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases")
    ap.add_argument("-n", type=int, default=300)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--examples-n", type=int, default=10)
    ap.add_argument("--steps", type=int, default=20)
    ap.add_argument("--batch", type=int, default=200)
    ap.add_argument("--keep")
    args = ap.parse_args()

    with tempfile.TemporaryDirectory() as tmp:
        cases = Path(args.cases) if args.cases else Path(tmp) / "cases"
        if not args.cases:
            generate(cases, args.n, args.seed, args.examples_n, args.steps)
        info = manifest(cases)
        files = sorted(cases.glob("*.t.sol"))
        if not files:
            sys.exit("erro: nenhum caso")
        steps = sum(info.get(f.name, ("", 0))[1] for f in files)

        failures = []
        outside = []
        batches = [files[i:i + args.batch] for i in range(0, len(files), args.batch)]
        for bi, batch in enumerate(batches):
            project = Path(tmp) / f"batch{bi}"
            (project / "test").mkdir(parents=True)
            (project / "foundry.toml").write_text(FOUNDRY_TOML)
            for f in batch:
                shutil.copy(f, project / "test" / f.name)
            for profile in ("default", "via-ir"):
                for f in batch:
                    if not (project / "test" / f.name).exists():
                        shutil.copy(f, project / "test" / f.name)
                results = run_batch(project, profile)
                for f in batch:
                    status, reason = results.get(f.name, ("ausente", "o teste não rodou"))
                    if status != "Success":
                        why = None if status == "não compila" else classify(project, profile, f.name, reason)
                        if why:
                            outside.append((f, profile, why, reason))
                        else:
                            failures.append((f, profile, status, reason))
                # os artefatos de um lote de via-IR passam de 1 GB: libera o disco já
                for d in ("out", "cache") if profile == "default" else ("out-via-ir", "cache-via-ir"):
                    shutil.rmtree(project / d, ignore_errors=True)
            shutil.rmtree(project, ignore_errors=True)
            print(f"lote {bi + 1}/{len(batches)}: {len(batch)} casos", flush=True)

        def codegen(profile):
            return "via-IR" if profile == "via-ir" else "legado"

        for f, profile, why, reason in outside:
            origin = info.get(f.name, ("?", 0))[0]
            print(f"fora do modelo: {f.name} ({origin}, {codegen(profile)}): {why}; {reason}")
        for f, profile, status, reason in failures:
            origin = info.get(f.name, ("?", 0))[0]
            print(f"DIVERGÊNCIA {f.name} ({origin}, {codegen(profile)}): {status} {reason}")
        if failures and args.keep:
            keep = Path(args.keep)
            keep.mkdir(parents=True, exist_ok=True)
            for f, _, _, _ in failures + outside:
                shutil.copy(f, keep / f.name)
        gen = sum(1 for f in files if f.name.startswith("Gen"))
        print(f"{len(files)} casos ({gen} programas gerados, {len(files) - gen} sequências de "
              f"exemplos), {steps} passos, {len(failures)} divergências, {len(outside)} fora do "
              f"modelo (legado e via-IR)")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
