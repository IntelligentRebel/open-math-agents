#!/usr/bin/env python3
"""Build the reciprocal-prime limit from pinned sources in an installed Mathlib."""
import argparse
import concurrent.futures
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def execute(args, cwd, env):
    run = subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True)
    if run.returncode:
        raise RuntimeError(f"{args[0]} failed in {cwd}\n{run.stdout}{run.stderr}")
    return (run.stdout + run.stderr).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    lab = HERE.parents[2]
    parser.add_argument("--build", type=Path,
                        help="output directory for the importable MertensWindow.olean")
    parser.add_argument("--mathlib", type=Path,
                        default=lab / "verification/mathlib4-33")
    parser.add_argument("--lean-bin", type=Path,
                        default=lab / "verification/lean-4.33.1-linux/bin")
    args = parser.parse_args()
    build = args.build.resolve() if args.build else Path(tempfile.mkdtemp(prefix="funnel-mertens-"))
    build.mkdir(parents=True, exist_ok=True)
    mathlib = args.mathlib.resolve()
    env = os.environ.copy()
    env["PATH"] = str(args.lean_bin.resolve()) + os.pathsep + env["PATH"]
    version = execute(["lean", "--version"], mathlib, env)
    commit = execute(["git", "rev-parse", "HEAD"], mathlib, env)
    if "version 4.33.1," not in version or commit != MATHLIB_COMMIT:
        raise ValueError(f"Toolchain mismatch: {version}, mathlib {commit}")
    for row in (HERE / "SHA256SUMS").read_text().splitlines():
        expected, rel = row.split("  ", 1)
        if digest(HERE / rel) != expected:
            raise ValueError(f"Source digest mismatch: {rel}")
    print(version, "mathlib", commit, sep="\n", flush=True)
    print(f"Build directory {build}", flush=True)
    # Keep every locally installed dependency needed by lake env.
    lake_path = execute(["lake", "env", "printenv", "LEAN_PATH"], mathlib, env)
    search = [str(build)] + [str((mathlib / p).resolve()) for p in lake_path.split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join(search)
    (build / "LEAN_PATH.txt").write_text(env["LEAN_PATH"] + "\n")
    upstream = HERE / "dependencies/LeanArchitect"
    sources = {f.relative_to(upstream): f for f in upstream.rglob("*.lean")}
    sources.update({
        Path("PrimeNumberTheoremAnd/EulerMaclaurin.lean"): HERE / "PNT33-EulerMaclaurin.lean",
        Path("PrimeNumberTheoremAnd/IEANTN/Mertens.lean"): HERE / "PNT33-Mertens.lean",
        Path("MertensDifference.lean"): HERE / "MertensDifference.lean",
        Path("MertensWindow.lean"): HERE / "MertensWindow.lean",
    })
    files = {}
    for rel, original in sources.items():
        target = build / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        if rel.name == "Mertens.lean":
            source = original.read_text()
            old = "Set.mem_setOf_eq"
            if source.count(old) != 1:
                raise ValueError("Unexpected upstream theorem spelling")
            target.write_text(source.replace(old, "Set.mem_ofPred_eq"))
        else:
            shutil.copyfile(original, target)
        files[".".join(rel.with_suffix("").parts)] = target
    pattern = re.compile(r"(?m)^(?:public |meta |private )*import\s+([\w.]+)")
    deps = {name: set(pattern.findall(path.read_text())) & files.keys()
            for name, path in files.items()}

    def compile_one(name):
        f = files[name]
        msg = execute(["lean", "-DwarningAsError=true", "-t", "0", "-R", str(build),
                       "-o", str(f.with_suffix(".olean")), str(f)], build, env)
        return name, msg

    compiled = set()
    while compiled != files.keys():
        ready = sorted(n for n in files if n not in compiled and deps[n] <= compiled)
        if not ready:
            raise RuntimeError("Import cycle")
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            for name, msg in pool.map(compile_one, ready):
                print("Built " + name, flush=True)
                if msg:
                    print(msg, flush=True)
                if name == "MertensWindow":
                    assert "depends on axioms: [propext, Classical.choice, Quot.sound]" in msg
        compiled.update(ready)
    execute(["leanchecker", "MertensWindow"], build, env)
    print("leanchecker MertensWindow passed", flush=True)


if __name__ == "__main__":
    main()
