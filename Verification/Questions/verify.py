"""Recompile and replay SourceQuestions, then check its public statements."""

import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCE = Path("SourceQuestions.lean")
CHECK = Path("Verification/Questions/Check.lean")


def run(*cmd, env):
    proc = subprocess.run(cmd, cwd=ROOT, env=env, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.stdout:
        print(proc.stdout.rstrip(), flush=True)
    proc.check_returncode()
    return proc.stdout


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    run("lean", "-j1", "--version", env=env)
    inputs = {path: (ROOT / path).read_bytes() for path in (SOURCE, CHECK)}
    for path, data in inputs.items():
        print(path.as_posix(), hashlib.sha256(data).hexdigest(), flush=True)
    if re.search(rb"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", inputs[SOURCE]):
        raise RuntimeError("Unexpected proof marker")
    with tempfile.TemporaryDirectory(dir=ROOT, prefix="QuestionsBuild") as tmp:
        env["LEAN_PATH"] = tmp + os.pathsep + env["LEAN_PATH"]
        run("lean", "-j1", "-o", Path(tmp) / "SourceQuestions.olean", SOURCE, env=env)
        print("SourceQuestions.lean compiled", flush=True)
        replay = run("leanchecker", "-v", "SourceQuestions", env=env)
        if "replaying SourceQuestions" not in replay.splitlines():
            raise RuntimeError("No replay of SourceQuestions")
        print("Kernel replay passed", flush=True)
        output = run("lean", "-j1", CHECK, env=env)
        if "PASS. Checked type origins and axiom dependencies of 10 theorems." not in output:
            raise RuntimeError("Missing type and axiom check")
    if any((ROOT / path).read_bytes() != data for path, data in inputs.items()):
        raise RuntimeError("An input changed during verification")


if __name__ == "__main__":
    main()
