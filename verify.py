"""Recompile every local module, audit its public results and replay the project.

Run with Python 3.10+ and Lean 4.24.0 on PATH. The LEAN_PATH environment
must contain the compiled Mathlib 4.24.0 dependencies. See README.md.
"""
import concurrent.futures
import graphlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCES = sorted((ROOT / "Triplet").glob("*.lean")) + [ROOT / "Triplet.lean"]
MODULES = {p.relative_to(ROOT).with_suffix("").as_posix().replace("/", "."): p for p in SOURCES}
IMPORT = re.compile(r"^import (Triplet(?:\.\w+)*)\s*$", re.MULTILINE)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-DwarningAsError=true"]


def run(args, env):
    proc = subprocess.run(args, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    if proc.returncode or "PANIC" in proc.stdout or "uncaught exception" in proc.stdout:
        raise RuntimeError(f"{' '.join(args)}\n{proc.stdout}")
    return proc.stdout


def verify(build):
    env = os.environ.copy()
    # Do not reuse previously built project modules. External Mathlib
    # artifacts are dependencies and are intentionally reused.
    external = [os.path.abspath(p) for p in env.get("LEAN_PATH", "").split(os.pathsep)
                if p and not (Path(p) / "Triplet").exists() and not (Path(p) / "Triplet.olean").exists()]
    env["LEAN_PATH"] = os.pathsep.join([str(build)] + external)
    env["LEAN_NUM_THREADS"] = "2"
    print(run(["lean", "--version"], env).strip())
    print("Clean source build (Lean, warnings treated as errors)", flush=True)
    (build / "Triplet").mkdir()
    graph = graphlib.TopologicalSorter()
    for name, file in MODULES.items():
        deps = IMPORT.findall(file.read_text())
        if not set(deps).issubset(MODULES):
            raise RuntimeError(f"Unknown local imports in {name}")
        graph.add(name, *deps)

    def compile_module(name):
        src = MODULES[name].relative_to(ROOT)
        target = build / src.with_suffix(".olean")
        output = run(["lean", *FLAGS, "-o", str(target), str(src)], env)
        if output.strip():
            print(output.strip())
        if not target.is_file():
            raise RuntimeError(f"Missing output for {name}")
        return name

    graph.prepare()
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        while graph.is_active():
            for name in pool.map(compile_module, sorted(graph.get_ready())):
                print("  OK ", name, flush=True)
                graph.done(name)
    print(f"Compiled all {len(MODULES)} project modules.", flush=True)
    for filename, title in [("Audit.lean", "Statements and axiom dependencies"),
                            ("StatementCheck.lean", "Independent restatement of the claims")]:
        print(f"\n{title}", flush=True)
        audit = run(["lean", *FLAGS, filename], env)
        print(audit, flush=True)
        source = (ROOT / filename).read_text()
        names = re.findall(r"^#print axioms ([\w.]+)", source, re.M)
        if not names:
            raise RuntimeError(f"No axiom checks in {filename}")
        prefix = "StatementCheck." if filename == "StatementCheck.lean" else ""
        for name in names:
            full = prefix + name
            line = re.search(r"'" + re.escape(full) + r"' depends on axioms:\s*\[([^\]]*)\]", audit)
            if not line or not {s.strip() for s in line[1].split(",")} <= AXIOMS:
                raise RuntimeError(f"Unexpected or missing axiom list for {full}")
        print(f"Checked {len(names)} axiom lists. Only the allowed standard axioms occur.", flush=True)
    print("\nSecond kernel pass", flush=True)
    replay = run(["lean", *FLAGS, "--run", "Replay.lean"], env)
    print(replay, end="")
    if "Kernel replay passed." not in replay or f"Project modules: {len(MODULES)}." not in replay:
        raise RuntimeError("Kernel replay incomplete")
    print("VERIFICATION PASSED")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="triplet-lean-") as tmp:
        verify(Path(tmp))
