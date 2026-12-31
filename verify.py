# SPDX-License-Identifier: MIT
"""Verify the distributed files, exact calculations and three Lean modules."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MODULES = ("Golden.Statement", "Golden.Proof", "Verify")
CHECKS = ("coefficients", "fast", "reverse", "windows")
TARGETS = (
    "Verified.power", "Verified.two_sided", "Verified.local_support",
    "Verified.random_centre", "root_gap", "Fast.global_budget",
    "Sweep.band_control", "Reverse.lower", "Rigid.Approximable.golden",
    "Fast.symmetric", "Fast.off_axis", "Audit.negative_at_log100",
    "Audit.counted_row", "Audit.tied_boundary", "Audit.excludes_upper_endpoint",
)


def ensure(ok, message):
    if not ok:
        raise SystemExit(message)


def run(args, env=None, show=False):
    result = subprocess.run(args, cwd=ROOT, env=env, text=True, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if show or result.returncode:
        print(result.stdout, end="", flush=True)
    ensure(result.returncode == 0, f"{args[0]} exited with status {result.returncode}")
    return result.stdout


def hashes():
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        ensure(path.is_relative_to(ROOT) and name not in seen, f"Invalid path {name}")
        ensure(sha256(path.read_bytes()).hexdigest() == digest, f"Hash mismatch for {name}")
        seen.add(name)
    required = {name.replace(".", "/") + ".lean" for name in MODULES}
    required.update(f"checks/verify_{name}.py" for name in CHECKS)
    required.update({
        ".gitattributes", ".gitignore", "LICENSE", "NOTICE.md", "README.md",
        "README.zh.md", "VERIFICATION.md", "lakefile.toml", "lean-toolchain", "verify.py",
        "evidence/Verify.txt", "evidence/arithmetic.txt", "paper/BUILD.md",
        "paper/STYLE-LICENSE", "paper/build.py", "paper/check_pdf.py",
        "paper/paper.pdf", "paper/paper.tex", "paper/requirements.txt",
    })
    ensure(required == seen, "Incorrect manifest entries")
    print(f"PASS SHA256SUMS ({len(seen)} files)", flush=True)


def arithmetic():
    for name in CHECKS:
        script = f"checks/verify_{name}.py"
        print(f"\nRunning {script}", flush=True)
        run([sys.executable, "-B", "-X", "utf8", script], show=True)


def check_sources():
    pattern = r"\b(?:sorry|admit|axiom|unsafe|native_decide|extern|implemented_by|sorryAx)\b"
    for name in MODULES:
        path = name.replace(".", "/") + ".lean"
        src = (ROOT / path).read_text(encoding="utf-8")
        ensure(not re.search(pattern, src), f"Inspect trust-sensitive token in {path}")
        if name == "Verify":
            ensure(src.count("fail_if_success") == 6, "Check negative control count")
    print("PASS source scan and six negative control sites", flush=True)


def environment(mathlib, cache):
    version = run(["lean", "--version"]).strip()
    ensure("version 4.33.1," in version and LEAN in version, f"Unexpected Lean {version}")
    print(version, flush=True)
    prefix = Path(run(["lean", "--print-prefix"]).strip())
    suffix = ".exe" if os.name == "nt" else ""
    checker = prefix / "bin" / ("leanchecker" + suffix)
    ensure(checker.is_file(), "The pinned Lean distribution must include leanchecker")

    def revision(folder, rev):
        head = run(["git", "-C", str(folder), "rev-parse", "HEAD"]).strip()
        ensure(head == rev, f"Unexpected revision for {folder.name}: {head}")
        print(f"PASS {folder.name} {head}", flush=True)

    revision(mathlib, MATHLIB)
    lock = json.loads(run(["git", "-C", str(mathlib), "show", "HEAD:lake-manifest.json"]))
    packages = [mathlib]
    for entry in lock["packages"]:
        packages.append(mathlib.parent / entry["name"])
        revision(packages[-1], entry["rev"])
    if cache is None:
        paths = [folder / ".lake/build/lib/lean" for folder in packages]
    else:
        paths = [cache.resolve(strict=True)]
        print("Using an explicitly supplied, trusted dependency cache", flush=True)
    for path in paths:
        ensure(not (path / "Golden").exists() and not (path / "Verify.olean").exists(),
               "Use dependency directories without project build products")
    for module in ("Golden/Statement.lean", "Golden/Proof.lean"):
        src = (ROOT / module).read_text(encoding="utf-8")
        for item in re.findall(r"^import (Mathlib\.[\w.]+)$", src, re.M):
            olean = item.replace(".", "/") + ".olean"
            ensure((paths[0] / olean).is_file(), f"Missing dependency {item}")
    return checker, os.pathsep.join(map(str, paths))


def axioms(output):
    rows = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
    names = {"Golden." + name for name in TARGETS}
    ensure(len(rows) == len(names) and {name for name, _ in rows} == names,
           "Unexpected axiom reports")
    for name, items in rows:
        ensure(set(items.split(", ")) == {"propext", "Classical.choice", "Quot.sound"},
               f"Unexpected axioms for {name}")
    print(f"PASS {len(rows)} axiom reports", flush=True)


def build(checker, libraries):
    with TemporaryDirectory(prefix="golden-dispersion-") as temp:
        dest = Path(temp).resolve()
        (dest / "Golden").mkdir()
        env = os.environ.copy()
        env["LEAN_PATH"] = str(dest) + os.pathsep + libraries
        env["LEAN_NUM_THREADS"] = "2"
        for name in MODULES:
            stem = name.replace(".", "/")
            print(f"\nCompiling {name}", flush=True)
            out = run(["lean", "-j2", "-DautoImplicit=false", "-DwarningAsError=true",
                       "-o", str(dest / (stem + ".olean")), stem + ".lean"],
                      env=env, show=True)
            if name == "Verify":
                axioms(out)
        env["LEAN_NUM_THREADS"] = "1"
        print("\nReplaying declarations relative to their imports", flush=True)
        log = run([str(checker), "-v", "Golden", "Verify"], env=env, show=True)
        replayed = re.findall(r"^replaying (\S+)$", log, re.M)
        ensure(sorted(replayed) == sorted(MODULES), "Unexpected replay list")
    print("PASS clean Lean build and kernel replay", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, default=ROOT / ".lake/packages/mathlib",
                        help="mathlib git checkout with its dependencies in sibling directories")
    parser.add_argument("--olean-cache", type=Path,
                        help="use a trusted merged dependency cache for the same revisions")
    parser.add_argument("--arithmetic-only", action="store_true",
                        help="run file and arithmetic checks without Lean")
    args = parser.parse_args()
    hashes()
    arithmetic()
    if not args.arithmetic_only:
        check_sources()
        build(*environment(args.mathlib.resolve(), args.olean_cache))


if __name__ == "__main__":
    main()
