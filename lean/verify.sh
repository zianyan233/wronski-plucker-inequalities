#!/bin/sh
set -eu
cd "$(dirname "$0")"
exec lake env python3 -I -B - <<'PY'
import os
import re
import subprocess
import tempfile
from pathlib import Path

modules = ("PluckerSplits",)
command = ["lean", "-j1", "-DwarningAsError=true"]
with tempfile.TemporaryDirectory(prefix="plucker-") as build:
    env = os.environ.copy()
    paths = [build] + ([env["LEAN_PATH"]] if env.get("LEAN_PATH") else [])
    env["LEAN_PATH"] = os.pathsep.join(paths)
    for module in modules:
        subprocess.run(command + ["-o", str(Path(build, module + ".olean")),
                                  module + ".lean"], env=env, check=True)
    report = subprocess.check_output(command + ["Probe.lean"], env=env, text=True)
expected = re.findall(r"^#print axioms (\S+)$", Path("Probe.lean").read_text(), re.M)
observed = re.findall(r"^'(.*?)' depends on axioms: \[([^\]]*)\]$", report, re.M)
allowed = {"propext", "Classical.choice", "Quot.sound"}
if len(set(expected)) != 5 or [name for name, _ in observed] != expected:
    raise SystemExit("Incomplete axiom report")
if any({entry.strip() for entry in names.split(",")} - allowed for _, names in observed):
    raise SystemExit("Unexpected axiom dependency")
print(report, end="")
PY
