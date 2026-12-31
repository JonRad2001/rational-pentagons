"""Rebuild Grid358 from source, replay it, then print and check its public results."""

import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[2]
source = Path("Grid358.lean")
audit = Path("Verification/Grid358/Check.lean")


def run(*cmd, env):
    p = subprocess.run(cmd, cwd=root, env=env, encoding="utf-8", stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.stdout:
        print(p.stdout.rstrip(), flush=True)
    p.check_returncode()
    return p.stdout


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    run("lean", "-j1", "--version", env=env)
    data = {path: (root / path).read_bytes() for path in (source, audit)}
    for path, content in data.items():
        print(path.as_posix(), hashlib.sha256(content).hexdigest(), flush=True)
    if re.search(rb"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", data[source]):
        raise RuntimeError("Unexpected proof marker in Grid358.lean")
    with tempfile.TemporaryDirectory(dir=root, prefix="Grid358Build") as tmp:
        env["LEAN_PATH"] = tmp + os.pathsep + env["LEAN_PATH"]
        run("lean", "-j1", "-o", Path(tmp) / "Grid358.olean", source, env=env)
        print("Grid358.lean compiled", flush=True)
        if "replaying Grid358" not in run("leanchecker", "-v", "Grid358", env=env).splitlines():
            raise RuntimeError("Missing replay")
        print("Kernel replay passed", flush=True)
        if "PASS. Four theorem dependency lists checked." not in run("lean", "-j1", audit, env=env):
            raise RuntimeError("Missing axiom report")
    if any((root / path).read_bytes() != content for path, content in data.items()):
        raise RuntimeError("Input changed during verification")


if __name__ == "__main__":
    main()
