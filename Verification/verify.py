"""Re-elaborate from source, replay compiled terms and audit declared dependencies.

Run with "lake env python3 Verification/verify.py" from the package root.
The verification scripts use only Python's standard library. The source census
covers explicitly named declarations in this package, not generated auxiliaries.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MODULES = ["EinheitsabstandRaum","ShortCycles","ProjectionConics","SymmetricPentagons","TriangleObstruction","ExceptionalCases","InducedCycles","InducedCyclesApplications","ExceptionalSpectrum","RemainingCases","RationalClassification","RationalFrames","PrimitiveConic","ConicResidues","DiagonalCoefficients","TwoConics","ReflectedNorms","RationalPentagonTheorem","EuclideanSpectrum","FourForms","PrimePatterns"]
ENTRY = r"^(?:@\[[^]]+\] )?(?:(?:noncomputable|protected) )?(theorem|lemma|def|abbrev|inductive|structure)\s+([^ :\n]+)"
REPORT = r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)"


def run(cmd, env=None):
    process = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             cwd=ROOT, text=True, encoding="utf-8", env=env)
    if process.returncode:
        print(process.stdout)
        process.check_returncode()
    return process.stdout.strip()


def census(source):
    # This project uses explicit "namespace A" / "end A" pairs, with named
    # declarations starting at the left margin, and no private declarations.
    scope = []
    for line in source.splitlines():
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        elif scope and line.strip() == "end " + scope[-1]:
            scope.pop()
        else:
            entry = re.match(ENTRY, line)
            if entry:
                kind, label = entry.groups()
                yield kind, ".".join(scope + [label])
    if scope:
        raise RuntimeError("Unclosed namespace in source census")


def check_module(name, tmp, env):
    src = ROOT / (name + ".lean")
    before = src.read_bytes()
    source = before.decode("utf-8")
    if re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", source):
        raise RuntimeError("Unexpected marker in " + name)
    entries = list(census(source))
    expect = {key for kind, key in entries}
    if not entries or len(entries) != len(expect):
        raise RuntimeError("Invalid declaration census in " + name)
    print(src.name, hashlib.sha256(before).hexdigest(), flush=True)
    obj = tmp / (name + ".olean")
    output = run(["lean", "-o", str(obj), src.name], env)
    for line in output.splitlines():
        match = re.fullmatch(REPORT, line)
        if not match or not set(filter(None, (match.group(2) or "").split(", "))) <= ALLOW:
            raise RuntimeError(output)
    print("Lean PASS", flush=True)
    replay = run(["leanchecker", "-v", name], env)
    if "replaying " + name not in replay:
        raise RuntimeError("Missing replay of " + name + "\n" + replay)
    print("leanchecker PASS", flush=True)
    audit = tmp / "Audit.lean"
    lines = ["import " + name] + ["#print axioms " + key for key in sorted(expect)]
    audit.write_text("\n".join(lines) + "\n", encoding="utf-8")
    answer = run(["lean", str(audit.relative_to(ROOT))], env)
    got = set()
    for line in answer.splitlines():
        hit = re.fullmatch(REPORT, line)
        if not hit:
            raise RuntimeError("Unexpected Lean diagnostic: " + line)
        decl, deps = hit.groups()
        if decl in got or not set(filter(None, (deps or "").split(", "))) <= ALLOW:
            raise RuntimeError("Unexpected axiom report: " + line)
        got.add(decl)
    if got != expect or before != src.read_bytes():
        raise RuntimeError("Incomplete coverage or source changed")
    print(answer)
    proofs = sum(kind in ("theorem", "lemma") for kind, key in entries)
    print("PASS", len(got), "declarations,", proofs, "theorems or lemmas", flush=True)


def main():
    version = run(["lean", "--version"])
    print(version)
    if "version 4.33.1," not in version:
        raise RuntimeError("Expected Lean 4.33.1")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    package = next(t for t in manifest["packages"] if t["name"] == "mathlib")
    rev = run(["git", "-C", str(ROOT / manifest["packagesDir"] / "mathlib"), "rev-parse", "HEAD"])
    if rev != MATHLIB or package["rev"] != MATHLIB:
        raise RuntimeError("Mathlib checkout or manifest differs from pinned revision")
    print("Mathlib", rev)
    with tempfile.TemporaryDirectory(prefix="AuditBuild", dir=ROOT) as folder:
        env = os.environ.copy()
        env["LEAN_PATH"] = folder + os.pathsep + env["LEAN_PATH"]
        for name in MODULES:
            check_module(name, Path(folder), env)


if __name__ == "__main__":
    main()
