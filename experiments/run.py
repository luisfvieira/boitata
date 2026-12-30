#!/usr/bin/env python3
"""Experimentos da F11c (ADR 0029): o Boitatá, o Echidna, o Medusa e o Foundry nos estudos de caso.

    experiments/run.py prepare            # gera experiments/work com o solpbt-exp
    experiments/run.py variants [opções]  # as campanhas dos estudos, várias sementes
    experiments/run.py mutants [opções]   # os mutantes das versões corretas, uma semente
    experiments/run.py report             # escreve experiments/RESULTADOS.md

Cada execução vira uma linha em experiments/results/*.csv (ou no diretório de
SOLPBT_EXP_RESULTS); uma linha já gravada não roda de novo, então a execução pode ser
interrompida e retomada. Os CSVs gravados no repositório já têm todas as execuções: para
refazê-las, aponte SOLPBT_EXP_RESULTS para um diretório novo, onde o report também escreve o
RESULTADOS.md. O orçamento é de cerca de 116 mil chamadas: o Boitatá roda 10 000 sequências de
até 30 passos, e as outras, 116 000 chamadas em sequências de 30 (o Medusa passa do limite; ver
o ADR 0029). O tempo é o de relógio do processo, sem a
compilação do Foundry (feita antes, com `forge build`); o Echidna e o Medusa compilam e rodam o
Slither dentro da execução (alguns segundos), como no uso normal.

Requer: cabal (boitata e solpbt-exp), echidna, medusa, crytic-compile, slither, solc 0.8.39 e forge.
"""

import argparse
import csv
import json
import os
import re
import shutil
import signal
import statistics
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXP = ROOT / "experiments"
WORK = EXP / "work"
DEFAULT_RESULTS = EXP / "results"
RESULTS = Path(os.environ.get("SOLPBT_EXP_RESULTS", DEFAULT_RESULTS)).resolve()

RUNS = 10000
CALLS = 116000
MAX_LENGTH = 30
TOOLS = ["boitata", "echidna", "medusa", "foundry"]
TIMEOUT = 1800

# estudo, arquivo, campanha da versão correta, contrato mutado, mutantes sorteados (None: todos)
STUDIES = [
    ("Bank", "case-studies/Bank.sol", "BankTest[IBank=Bank]", "Bank", None),
    ("ERC20", "case-studies/ERC20.sol", "TokenTest[IERC20=Token]", "Token", None),
    ("BlackJack", "case-studies/BlackJack.sol", "BlackJackTest[IBlackJack=BlackJack]", "BlackJack", 100),
    ("ERC4626", "case-studies/ERC4626.sol", "VaultTest[IERC4626=Vault]", "Vault", 100),
]
SAMPLE_SEED = 1

FIELDS = ["kind", "study", "campaign", "dir", "tool", "seed", "verdict", "seconds", "calls",
          "cx_len", "failure", "operator", "location"]

ANSI = re.compile(r"\x1b\[[0-9;]*m")


def env():
    e = dict(os.environ)
    home = Path.home()
    extra = [home / ".local/bin", home / ".ghcup/bin", home / ".foundry/bin"]
    e["PATH"] = os.pathsep.join([str(p) for p in extra] + [e.get("PATH", "")])
    return e


ENV = env()


def cabal_bin(name):
    out = subprocess.run(["cabal", "list-bin", "-v0", "exe:" + name], cwd=ROOT, env=ENV,
                         capture_output=True, text=True, check=True)
    return out.stdout.strip()


def study_of(campaign):
    for s, _, correct, _, _ in STUDIES:
        if campaign.split("[")[0] == correct.split("[")[0]:
            return s
    return "?"


# * Preparação

def prepare(args):
    subprocess.run(["cabal", "build", "-v0", "exe:boitata", "exe:solpbt-exp"], cwd=ROOT, env=ENV, check=True)
    exp = cabal_bin("solpbt-exp")
    if WORK.exists():
        shutil.rmtree(WORK)
    common = ["--config", "case-studies/boitata.toml", "--calls", str(CALLS), "--max-length", str(MAX_LENGTH)]
    for study, path, campaign, target, limit in STUDIES:
        subprocess.run([exp, "campaigns", path, "--out", str(WORK / "variants")] + common,
                       cwd=ROOT, env=ENV, check=True, stdout=subprocess.DEVNULL)
        cmd = [exp, "mutants", path, "--campaign", campaign, "--target", target,
               "--out", str(WORK / "mutants" / study)] + common
        if limit:
            cmd += ["--limit", str(limit), "--sample-seed", str(SAMPLE_SEED)]
        subprocess.run(cmd, cwd=ROOT, env=ENV, check=True)


# * Execução das ferramentas

def timed(cmd, cwd, extra_env=None, timeout=TIMEOUT):
    """Roda até o fim; devolve (código, saída, segundos). Código None: tempo esgotado."""
    e = ENV | (extra_env or {})
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, cwd=cwd, env=e, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout + p.stderr, time.monotonic() - t0
    except subprocess.TimeoutExpired:
        return None, "", time.monotonic() - t0


def streamed(cmd, cwd, on_line, timeout=TIMEOUT):
    """Roda lendo a saída linha a linha, com o instante de cada uma (desde o início).
    on_line(texto, instante) devolve True para interromper o processo com SIGINT (a ferramenta
    ainda imprime o relatório). Devolve (código, [(instante, linha)])."""
    t0 = time.monotonic()
    p = subprocess.Popen(cmd, cwd=cwd, env=ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         errors="replace")
    lines = []
    stopped = False
    for line in p.stdout:
        t = time.monotonic() - t0
        lines.append((t, line.rstrip("\n")))
        if not stopped and on_line(ANSI.sub("", line), t):
            p.send_signal(signal.SIGINT)
            stopped = True
        if t > timeout and not stopped:
            p.kill()
            return None, lines
    return p.wait(), lines


def result(verdict, seconds, calls="", cx_len="", failure=""):
    return {"verdict": verdict, "seconds": f"{seconds:.2f}", "calls": calls, "cx_len": cx_len,
            "failure": failure}


def last_line(out):
    ls = [l for l in out.strip().splitlines() if l.strip()]
    return ls[-1][:200] if ls else ""


def run_boitata(d, seed, bins):
    """Detecção: uma execução com candidates = 1 e shrink-budget = 0 (para na primeira falha, sem
    reduzir). Com falha, outra execução com a configuração padrão dá o contraexemplo reduzido."""
    detect = d / "boitata-detect.toml"
    text = (d / "boitata.toml").read_text() + "\n[test]\ncandidates = 1\nshrink-budget = 0\n"
    if not detect.exists() or detect.read_text() != text:
        # atômico: outra semente do mesmo diretório pode estar lendo o arquivo
        tmp = d / f".boitata-detect.{threading.get_ident()}.toml"
        tmp.write_text(text)
        os.replace(tmp, detect)
    base = [bins["boitata"], "test", "Program.sol", "--seed", str(seed), "--runs", str(RUNS),
            "--max-length", str(MAX_LENGTH)]
    code, out, secs = timed(base + ["--config", "boitata-detect.toml"], d)
    if code is None:
        return result("timeout", secs)
    if re.search(r"^\s+FAILED", out, re.M):
        calls = re.search(r"after (\d+) step", out)
        lines = out.splitlines()
        failure = next((lines[i - 1].strip() for i, l in enumerate(lines) if "counterexample with" in l and i > 0), "")
        code2, out2, _ = timed(base + ["--config", "boitata.toml"], d)
        cx = re.search(r"counterexample with (\d+) step", out2 or "")
        return result("fail", secs, calls.group(1) if calls else "", cx.group(1) if cx else "", failure)
    if code == 0 and re.search(r"^\s+OK\s", out, re.M):
        m = re.search(r"(\d+) steps,", out)
        return result("pass", secs, m.group(1) if m else "")
    return result("error", secs, failure=last_line(out))


def clean_crytic(t):
    shutil.rmtree(t, ignore_errors=True)


def private_copy(d):
    """Uma cópia de tools/ só desta execução: o Echidna e o Medusa escrevem crytic-export no
    diretório, e execuções em paralelo não podem dividi-lo."""
    import tempfile
    tmp = WORK / "tmp"
    tmp.mkdir(parents=True, exist_ok=True)
    t = Path(tempfile.mkdtemp(dir=tmp))
    for f in ["Tools.sol", "Harness.sol", "echidna.yaml", "medusa.json"]:
        shutil.copy(d / "tools" / f, t / f)
    return t


FORGE_LOCKS = {}
FORGE_LOCKS_GUARD = threading.Lock()


def forge_lock(t):
    with FORGE_LOCKS_GUARD:
        return FORGE_LOCKS.setdefault(str(t), threading.Lock())


ECHIDNA_TS = re.compile(r"^\[(\d{4}-\d\d-\d\d \d\d:\d\d:\d\d\.\d+)\]")


def echidna_time(line):
    m = ECHIDNA_TS.match(line)
    if not m:
        return None
    from datetime import datetime
    return datetime.strptime(m.group(1)[:26], "%Y-%m-%d %H:%M:%S.%f").timestamp()


def run_echidna(d, seed, bins):
    """Tempo: os instantes do próprio log, de "Starting FuzzerAgent" a "falsified!" (sem a
    compilação e o Slither). O Echidna 2.4 continua depois da falha mesmo com stopOnFail; quando
    o shrinking termina (uma linha de status sem "shrinking:"), recebe SIGINT e imprime o
    relatório com a sequência reduzida."""
    t = private_copy(d)
    st = {"falsified": False}

    def on_line(line, _):
        if "falsified!" in line:
            st["falsified"] = True
        return st["falsified"] and "[status]" in line and "shrinking:" not in line

    code, lines = streamed(["echidna", "Harness.sol", "--contract", "SolpbtHarness", "--config", "echidna.yaml",
                            "--format", "text", "--seed", str(seed)], t, on_line)
    clean_crytic(t)
    out = "\n".join(ANSI.sub("", l) for _, l in lines)
    if code is None:
        return result("timeout", lines[-1][0] if lines else 0)
    start = next((echidna_time(l) for _, l in lines if "Starting FuzzerAgent" in l), None)
    detect = next((echidna_time(l) for _, l in lines if "falsified!" in l), None)
    end = next((echidna_time(l) for _, l in reversed(lines) if echidna_time(l) is not None), None)
    tests = re.findall(r"^(invariant_\w+): (passing|failed!)", out, re.M)
    if not tests or start is None:
        return result("error", 0, failure=last_line(out))
    failed = [n for n, s in tests if s.startswith("failed")]
    if not failed:
        calls = re.search(r"Total calls: (\d+)", out)
        return result("pass", (end or start) - start, calls.group(1) if calls else "")
    final = out[out.rfind(failed[0] + ": failed!"):]
    seq = final.split("Call sequence:", 1)[1] if "Call sequence:" in final else ""
    n = 0
    for l in seq.splitlines()[1:]:
        if not l.strip():
            break
        if l.strip().startswith("SolpbtHarness."):
            n += 1
    return result("fail", (detect or end) - start, "", str(n), failed[0])


def run_medusa(d, seed, bins):
    """Tempo: instante da linha "Shrinking call sequence" (a detecção) menos o de "Fuzzing with"
    (sem a compilação e o Slither). O Medusa não aceita semente: cada execução é independente."""
    t = private_copy(d)
    code, lines = streamed(["medusa", "fuzz", "--config", "medusa.json", "--no-color"], t, lambda l, _: False)
    clean_crytic(t)
    out = "\n".join(ANSI.sub("", l) for _, l in lines)
    if code is None:
        return result("timeout", lines[-1][0] if lines else 0)
    start = next((tt for tt, l in lines if "Fuzzing with" in l), None)
    detect = next((tt for tt, l in lines if "Shrinking call sequence" in l or "[FAILED]" in l), None)
    failed = re.findall(r"\[FAILED\] Property Test: SolpbtHarness\.(invariant_\w+)", out)
    if start is None:
        return result("error", 0, failure=last_line(out))
    if failed:
        seq = out.split("failed after the following call sequence:", 1)[1].split("[Execution Trace]", 1)[0] \
            if "failed after the following call sequence:" in out else ""
        n = len(re.findall(r"^\d+\) ", seq, re.M))
        return result("fail", (detect or lines[-1][0]) - start, "", str(n), failed[0])
    if "Test summary" in out:
        calls = re.findall(r"calls:\s+(\d+)", out)
        end = next((tt for tt, l in lines if "Fuzzer stopped" in l), lines[-1][0])
        return result("pass", end - start, calls[-1] if calls else "")
    return result("error", 0, failure=last_line(out))


FOUNDRY_DURATION = re.compile(r"(\d+(?:\.\d+)?)(ns|µs|ms|s|m)\b")


def foundry_seconds(s):
    unit = {"ns": 1e-9, "µs": 1e-6, "ms": 1e-3, "s": 1.0, "m": 60.0}
    return sum(float(v) * unit[u] for v, u in FOUNDRY_DURATION.findall(s or ""))


def forge_invariant(t, seed, shrink):
    shutil.rmtree(t / "cache" / "invariant", ignore_errors=True)
    extra = {} if shrink else {"FOUNDRY_INVARIANT_SHRINK_RUN_LIMIT": "0"}
    code, out, secs = timed(["forge", "test", "--match-contract", "SolpbtInvariants", "--fuzz-seed", str(seed),
                             "--json"], t, extra)
    shutil.rmtree(t / "cache" / "invariant", ignore_errors=True)
    if code is None:
        return None, secs
    try:
        data, _ = json.JSONDecoder().raw_decode(out[out.index("{"):])
        return data["test/Solpbt.t.sol:SolpbtInvariants"]["test_results"]["invariant_solpbt()"], secs
    except (ValueError, KeyError) as e:
        return {"status": "error", "reason": f"saída do forge: {e} {last_line(out)}"}, secs


def run_foundry(d, seed, bins):
    """Detecção: uma execução com shrink_run_limit = 0; o tempo é o "duration" do teste (sem a
    compilação, feita antes). Com falha, outra execução com o shrinking padrão dá o contraexemplo."""
    t = d / "tools"
    with forge_lock(t):
        return run_foundry_in(t, seed)


def run_foundry_in(t, seed):
    if not (t / "out").exists():
        b = subprocess.run(["forge", "build"], cwd=t, env=ENV, capture_output=True, text=True)
        if b.returncode != 0:
            return result("error", 0.0, failure="forge build: " + last_line(b.stderr))
    r, secs = forge_invariant(t, seed, shrink=False)
    if r is None:
        return result("timeout", secs)
    if r["status"] not in ("Success", "Failure"):
        return result("error", secs, failure=str(r.get("reason")))
    inv = r.get("kind", {}).get("Invariant", {})
    calls = str(inv.get("calls", ""))
    dur = foundry_seconds(r.get("duration"))
    if r["status"] == "Success":
        return result("pass", dur, calls)
    fails = (r.get("invariant_failures") or []) + (r.get("invariant_handler_failures") or [])
    reason = str(fails[0].get("reason") or fails[0].get("name")) if fails else str(r.get("reason"))
    r2, _ = forge_invariant(t, seed, shrink=True)
    fails2 = ((r2 or {}).get("invariant_failures") or []) + ((r2 or {}).get("invariant_handler_failures") or [])
    seq = ((fails2[0].get("counterexample") or {}).get("Sequence") if fails2 else None) or [0, []]
    return result("fail", dur, calls, str(len(seq[1])) if fails2 else "", reason)


RUNNERS = {"boitata": run_boitata, "echidna": run_echidna, "medusa": run_medusa, "foundry": run_foundry}


def tool_name(t):
    """Os resultados gravados antes da 0.3.0 chamam o Boitatá de solpbt (ADR 0042)."""
    return "boitata" if t == "solpbt" else t


def load_done(path):
    if not path.exists():
        return set()
    with path.open() as f:
        return {(r["dir"], tool_name(r["tool"]), r["seed"]) for r in csv.DictReader(f)}


def append(path, row):
    new = not path.exists()
    with path.open("a", newline="") as f:
        w = csv.DictWriter(f, fieldnames=FIELDS)
        if new:
            w.writeheader()
        w.writerow(row)


def run_jobs(path, jobs, bins, parallel):
    done = load_done(path)
    todo = [j for j in jobs if (j["dir"], j["tool"], str(j["seed"])) not in done]
    print(f"{len(todo)} execuções ({len(jobs) - len(todo)} já gravadas)", flush=True)

    def one(j):
        r = RUNNERS[j["tool"]](j["path"], j["seed"], bins)
        row = {k: j.get(k, "") for k in FIELDS} | r
        row["seed"] = str(j["seed"])
        return row

    k = 0
    with ThreadPoolExecutor(max_workers=parallel) as ex:
        # cada resultado é gravado assim que termina (a execução pode ser interrompida)
        for fut in as_completed([ex.submit(one, j) for j in todo]):
            row = fut.result()
            k += 1
            append(path, row)
            print(f"[{k}/{len(todo)}] {row['dir']} {row['tool']} s{row['seed']}: {row['verdict']} "
                  f"{row['seconds']}s calls={row['calls']} cx={row['cx_len']} {row['failure']}", flush=True)


def selected_tools(args):
    return [t for t in args.tools.split(",") if t]


def seeds_of(spec):
    if "-" in spec:
        a, b = spec.split("-")
        return list(range(int(a), int(b) + 1))
    return [int(x) for x in spec.split(",")]


def variants(args):
    bins = {"boitata": cabal_bin("boitata")}
    jobs = []
    for d in sorted((WORK / "variants").iterdir()):
        if args.only and not re.search(args.only, d.name):
            continue
        meta = json.loads((d / "meta.json").read_text())
        for seed in seeds_of(args.seeds):
            for tool in selected_tools(args):
                jobs.append({"kind": "variant", "study": study_of(meta["campaign"]), "campaign": meta["campaign"],
                             "dir": d.name, "path": d, "tool": tool, "seed": seed})
    RESULTS.mkdir(parents=True, exist_ok=True)
    run_jobs(RESULTS / "variants.csv", jobs, bins, args.jobs)


def mutants(args):
    bins = {"boitata": cabal_bin("boitata")}
    jobs = []
    for study, _, _, _, _ in STUDIES:
        sd = WORK / "mutants" / study
        if not sd.exists():
            continue
        for d in sorted(p for p in sd.iterdir() if p.is_dir()):
            if args.only and not re.search(args.only, f"{study}/{d.name}"):
                continue
            meta = json.loads((d / "meta.json").read_text())
            m = meta["mutant"]
            for tool in selected_tools(args):
                jobs.append({"kind": "mutant", "study": study, "campaign": meta["campaign"],
                             "dir": f"{study}/{d.name}", "path": d, "tool": tool, "seed": args.seed,
                             "operator": m["operator"], "location": m["location"]})
    RESULTS.mkdir(parents=True, exist_ok=True)
    run_jobs(RESULTS / "mutants.csv", jobs, bins, args.jobs)


# * Relatório

def read_rows(name):
    p = RESULTS / name
    if not p.exists():
        return []
    with p.open() as f:
        return [{**r, "tool": tool_name(r["tool"])} for r in csv.DictReader(f)]


def med(xs, integer=False):
    xs = [float(x) for x in xs if x not in ("", None)]
    if not xs:
        return "—"
    m = statistics.median(xs)
    if integer:
        return f"{m:.0f}"
    return f"{m:.2f}" if m < 1 else f"{m:.1f}" if m < 100 else f"{m:.0f}"


def report_path():
    """O relatório dos resultados gravados no repositório é experiments/RESULTADOS.md; o de outro
    diretório de resultados (SOLPBT_EXP_RESULTS) fica nele, para não sobrescrever o gravado."""
    if RESULTS == DEFAULT_RESULTS.resolve():
        return EXP / "RESULTADOS.md"
    return RESULTS / "RESULTADOS.md"


def shown(p):
    try:
        return p.relative_to(ROOT).as_posix()
    except ValueError:
        return p.as_posix()


def report(args):
    out = report_path()
    adr = Path(os.path.relpath(ROOT / "docs/decisoes/0029-f11c-mutacao-comparacao.md", out.parent))
    lines = []
    w = lines.append
    w("# Resultados da F11c: mutantes e comparação com Echidna, Medusa e Foundry")
    w("")
    w(f"Gerado por `experiments/run.py report` a partir de `{shown(RESULTS)}/*.csv`. O método está no")
    w(f"[ADR 0029]({adr.as_posix()}).")
    w("")
    tools = TOOLS
    rows = read_rows("variants.csv")
    if rows:
        w("## Estudos de caso")
        w("")
        w("Cada célula: sementes (de 10) em que a ferramenta achou a falha, mediana do tempo de fuzzing")
        w("até a detecção (s), mediana das chamadas até a detecção (só o Boitatá e o Foundry as informam")
        w("com exatidão) e mediana do tamanho do contraexemplo reduzido (passos). Nas versões corretas,")
        w("a célula traz as execuções sem falha e a mediana do tempo da campanha inteira (cerca de 116")
        w("mil chamadas).")
        w("")
        w("| Campanha | " + " | ".join(tools) + " |")
        w("|---|" + "---|" * len(tools))
        camps = []
        for r in rows:
            if r["campaign"] not in camps:
                camps.append(r["campaign"])
        for c in camps:
            cells = []
            for t in tools:
                rs = [r for r in rows if r["campaign"] == c and r["tool"] == t]
                if not rs:
                    cells.append("—")
                    continue
                fails = [r for r in rs if r["verdict"] == "fail"]
                errs = [r for r in rs if r["verdict"] in ("error", "timeout")]
                correct = c in [camp for _, _, camp, _, _ in STUDIES]
                if correct:
                    passed = [r for r in rs if r["verdict"] == "pass"]
                    cell = f"{len(passed)}/{len(rs)} ok · {med(r['seconds'] for r in passed)} s"
                    if fails:
                        cell += f" · **{len(fails)} falso(s) positivo(s)**"
                else:
                    cell = (f"{len(fails)}/{len(rs)} · {med(r['seconds'] for r in fails)} s · "
                            f"{med((r['calls'] for r in fails), True)} ch · {med((r['cx_len'] for r in fails), True)} p")
                if errs:
                    cell += f" · {len(errs)} erro(s)"
                cells.append(cell)
            w(f"| `{c}` | " + " | ".join(cells) + " |")
        w("")
    mrows = read_rows("mutants.csv")
    if mrows:
        w("## Mutantes")
        w("")
        w("Mutantes mortos (a campanha da versão correta falha) sobre os mutantes executados, por estudo e")
        w("por ferramenta, com uma semente. \"Alguma\" conta os mortos por pelo menos uma ferramenta;")
        w("\"só ela\" conta os que só aquela ferramenta matou.")
        w("")
        w("| Estudo | Mutantes | " + " | ".join(tools) + " | Alguma |")
        w("|---|---|" + "---|" * len(tools) + "---|")
        by = {}
        for r in mrows:
            by.setdefault((r["study"], r["dir"]), {})[r["tool"]] = r
        studies = [s for s, *_ in STUDIES]
        survivors = []
        for s in studies + ["Total"]:
            ms = {k: v for k, v in by.items() if s == "Total" or k[0] == s}
            if not ms:
                continue
            cells = []
            for t in tools:
                killed = sum(1 for v in ms.values() if t in v and v[t]["verdict"] == "fail")
                ran = sum(1 for v in ms.values() if t in v)
                only = sum(1 for v in ms.values() if t in v and v[t]["verdict"] == "fail"
                           and all(v[o]["verdict"] != "fail" for o in v if o != t))
                pct = f"{100 * killed / ran:.0f}%" if ran else "—"
                cells.append(f"{killed}/{ran} ({pct}) · só ela: {only}")
            anyk = sum(1 for v in ms.values() if any(x["verdict"] == "fail" for x in v.values()))
            w(f"| {s} | {len(ms)} | " + " | ".join(cells) + f" | {anyk} ({100 * anyk / len(ms):.0f}%) |")
            if s != "Total":
                survivors += [(k, v) for k, v in ms.items() if not any(x["verdict"] == "fail" for x in v.values())]
        w("")
        w("Tempo mediano por mutante (s), mortos e vivos:")
        w("")
        w("| Ferramenta | Mortos | Vivos |")
        w("|---|---|---|")
        for t in tools:
            ts = [v[t] for v in by.values() if t in v]
            w(f"| {t} | {med(r['seconds'] for r in ts if r['verdict'] == 'fail')} | "
              f"{med(r['seconds'] for r in ts if r['verdict'] == 'pass')} |")
        w("")
        w("Por operador (mortos por alguma ferramenta / total):")
        w("")
        ops = sorted({r["operator"] for r in mrows})
        w("| Operador | " + " | ".join(tools) + " | Alguma |")
        w("|---|" + "---|" * len(tools) + "---|")
        for o in ops:
            ms = {k: v for k, v in by.items() if next(iter(v.values()))["operator"] == o}
            cells = [f"{sum(1 for v in ms.values() if t in v and v[t]['verdict'] == 'fail')}/{len(ms)}" for t in tools]
            anyk = sum(1 for v in ms.values() if any(x["verdict"] == "fail" for x in v.values()))
            w(f"| {o} | " + " | ".join(cells) + f" | {anyk}/{len(ms)} |")
        w("")
        if survivors:
            w("### Mutantes vivos em todas as ferramentas")
            w("")
            w("| Mutante | Operador | Lugar | Original | Mutante |")
            w("|---|---|---|---|---|")
            for (s, dname), v in sorted(survivors):
                meta = json.loads((WORK / "mutants" / dname / "meta.json").read_text())["mutant"] \
                    if (WORK / "mutants" / dname / "meta.json").exists() else {}
                before = " ".join(meta.get("before", [])).replace("|", "\\|")
                after = " ".join(meta.get("after", [])).replace("|", "\\|")
                r0 = next(iter(v.values()))
                w(f"| {dname} | {r0['operator']} | {r0['location']} | `{before}` | `{after}` |")
            w("")
        errs = [r for r in mrows + rows if r["verdict"] in ("error", "timeout")]
        if errs:
            w("### Erros")
            w("")
            for r in errs:
                w(f"- {r['dir']} · {r['tool']} · semente {r['seed']}: {r['verdict']} {r['failure']}")
            w("")
    out.write_text("\n".join(lines))
    print(f"escrito {shown(out)}")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("prepare")
    v = sub.add_parser("variants")
    v.add_argument("--seeds", default="1-10")
    v.add_argument("--tools", default=",".join(TOOLS))
    v.add_argument("--only", default="")
    v.add_argument("--jobs", type=int, default=1)
    m = sub.add_parser("mutants")
    m.add_argument("--seed", type=int, default=1)
    m.add_argument("--tools", default=",".join(TOOLS))
    m.add_argument("--only", default="")
    m.add_argument("--jobs", type=int, default=1)
    sub.add_parser("report")
    args = ap.parse_args()
    {"prepare": prepare, "variants": variants, "mutants": mutants, "report": report}[args.cmd](args)


if __name__ == "__main__":
    sys.exit(main())
