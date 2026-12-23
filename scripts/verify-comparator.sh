#!/usr/bin/env bash
# Run Lean FRO Comparator with bundled external kernels (con-ron and nanoda) using a
# temporary config derived from comparator.json so comparator.json stays portable.
set -euo pipefail
cd "$(dirname "$0")/.."
cfg=$(mktemp)
trap 'rm -f "$cfg"' EXIT
python3 - "$cfg" "$(lean --print-prefix)" <<'PY'
import json
import sys
from pathlib import Path

out_path, prefix = map(Path, sys.argv[1:])
cfg = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
assert set(cfg) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
cfg["external_kernels"] = {
    "con-ron": [str(prefix / "bin/con-ron"), "--verified"],
    "nanoda": [str(prefix / "bin/nanoda_bin")],
}
out_path.write_text(json.dumps(cfg), encoding="utf-8")
PY
lake comparator --config "$cfg" "$@"
