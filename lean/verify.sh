#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
./locked.sh bash -euc '
  lean --version
  lake build
' 2>&1 | tee build.log
python3 - <<'PY'
from pathlib import Path
log = Path("build.log").read_text()
for declaration in ("quadratic_criterion", "plucker_criterion", "contraction",
                    "refined_bound", "refined_suffices"):
    audit = f"'Plucker.{declaration}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if audit not in log:
        raise SystemExit(f"Missing or unexpected audit for {declaration}")
PY
