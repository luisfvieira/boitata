#!/usr/bin/env python3
"""Confere o corpus do MiniSol (tests/minisol) e os exemplos (examples) contra o solc.

Cada caso do corpus começa com um cabeçalho:

    // solc: ok | error <trecho da mensagem de erro do solc>
    // minisol: ok | reject type | reject R-... | reject OUT-...

O script verifica:
  * a consistência do cabeçalho com o princípio P1 da especificação: o MiniSol só aceita o
    que o solc aceita; "reject type" se e só se o solc rejeita; R-... e OUT-... só em
    programas que o solc aceita;
  * que os identificadores R-... e OUT-... estão definidos na especificação
    (\\rdef{...} em docs/semantica/*.tex);
  * que o solc 0.8.39 aceita ou rejeita cada caso como declarado (o trecho da mensagem deve
    aparecer na saída). Casos aceitos são compilados com os dois geradores (legado e
    --via-ir);
  * que todo arquivo em examples/ compila com os dois geradores.

Uso: scripts/check-corpus.py [--solc CAMINHO]
"""
import argparse
import concurrent.futures
import os
import pathlib
import re
import shutil
import subprocess
import sys

SOLC_VERSION = "0.8.39"
ROOT = pathlib.Path(__file__).resolve().parent.parent
CORPUS = ROOT / "tests" / "minisol"
EXAMPLES = ROOT / "examples"
SPEC = ROOT / "docs" / "semantica"

HEADER_SOLC = re.compile(r"^// solc: (ok|error (?P<msg>.+))$", re.M)
HEADER_MINISOL = re.compile(r"^// minisol: (ok|reject (?P<tag>type|(?:R|OUT)-[A-Z-]+))$", re.M)
TAG_DEF = re.compile(r"\\rdef\{((?:R|OUT)-[A-Z-]+)\}")


def find_solc(explicit):
    candidates = [explicit, os.environ.get("SOLC"), shutil.which("solc"),
                  f"~/.svm/{SOLC_VERSION}/solc-{SOLC_VERSION}",
                  f"~/.local/share/svm/{SOLC_VERSION}/solc-{SOLC_VERSION}"]
    for c in candidates:
        if not c:
            continue
        path = os.path.expanduser(c)
        if not os.path.isfile(path):
            continue
        out = subprocess.run([path, "--version"], capture_output=True, text=True).stdout
        if f"Version: {SOLC_VERSION}" in out:
            return path
    sys.exit(f"erro: solc {SOLC_VERSION} não encontrado (use --solc, $SOLC, ou rode "
             "`forge build` em ci/smoke para o Foundry baixá-lo)")


def compile_file(solc, path, via_ir):
    cmd = [solc, "--bin", str(path)] + (["--via-ir"] if via_ir else [])
    p = subprocess.run(cmd, capture_output=True, text=True)
    return p.returncode == 0, p.stderr


def check_case(solc, path, tags):
    text = path.read_text()
    rel = path.relative_to(ROOT)
    m_solc, m_mini = HEADER_SOLC.search(text), HEADER_MINISOL.search(text)
    if not m_solc or not m_mini:
        return [f"{rel}: cabeçalho ausente ou malformado"]
    errs = []
    solc_ok = m_solc.group(1) == "ok"
    tag = m_mini.group("tag")  # None quando o MiniSol aceita
    if tag is None and not solc_ok:
        errs.append(f"{rel}: MiniSol aceita, mas o solc rejeita (viola P1)")
    if tag == "type" and solc_ok:
        errs.append(f"{rel}: 'reject type' exige que o solc rejeite")
    if tag not in (None, "type") and not solc_ok:
        errs.append(f"{rel}: {tag} exige que o solc aceite (senão use 'reject type')")
    if tag not in (None, "type") and tag not in tags:
        errs.append(f"{rel}: identificador {tag} não está definido na especificação")

    ok, stderr = compile_file(solc, path, via_ir=False)
    if solc_ok and not ok:
        errs.append(f"{rel}: esperado 'solc: ok', mas o solc rejeitou:\n{stderr}")
    elif not solc_ok and ok:
        errs.append(f"{rel}: esperado erro do solc, mas compilou")
    elif not solc_ok and m_solc.group("msg") not in stderr:
        errs.append(f"{rel}: o erro do solc não contém {m_solc.group('msg')!r}:\n{stderr}")
    if solc_ok and ok:
        ok_ir, stderr_ir = compile_file(solc, path, via_ir=True)
        if not ok_ir:
            errs.append(f"{rel}: compila no legado mas não com --via-ir:\n{stderr_ir}")
    return errs


def check_example(solc, path):
    rel = path.relative_to(ROOT)
    errs = []
    for via_ir in (False, True):
        ok, stderr = compile_file(solc, path, via_ir)
        if not ok:
            errs.append(f"{rel}: não compila{' com --via-ir' if via_ir else ''}:\n{stderr}")
    return errs


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--solc")
    args = ap.parse_args()
    solc = find_solc(args.solc)

    tags = set()
    for tex in SPEC.glob("*.tex"):
        tags |= set(TAG_DEF.findall(tex.read_text()))
    if not tags:
        sys.exit("erro: nenhum identificador \\rdef{...} encontrado na especificação")

    cases = sorted(CORPUS.rglob("*.sol"))
    examples = sorted(EXAMPLES.glob("*.sol")) if EXAMPLES.is_dir() else []
    with concurrent.futures.ThreadPoolExecutor() as pool:
        results = list(pool.map(lambda p: check_case(solc, p, tags), cases))
        results += list(pool.map(lambda p: check_example(solc, p), examples))
    errors = [e for r in results for e in r]

    used = set()
    for p in cases:
        m = HEADER_MINISOL.search(p.read_text())
        if m and m.group("tag") not in (None, "type"):
            used.add(m.group("tag"))
    untested = sorted(tags - used)

    for e in errors:
        print(f"FALHA {e}")
    print(f"{len(cases)} casos, {len(examples)} exemplos, {len(errors)} falhas "
          f"(solc {SOLC_VERSION}: {solc})")
    if untested:
        print("identificadores sem caso no corpus: " + ", ".join(untested))
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
