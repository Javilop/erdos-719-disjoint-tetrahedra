#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version | grep -F 'version 4.33.1'
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp formal/Steps.lean formal/expected.txt "$work/"
(
  cd "$work"
  export LEAN_PATH="$work"
  lean -j2 -o Steps.olean Steps.lean | tee axioms.txt
  diff -u expected.txt axioms.txt
  leanchecker --fresh -v Steps | tee replay.txt
  grep -Fqx 'replaying Steps with --fresh' replay.txt
  python3 -B - <<'PY'
from pathlib import Path
import subprocess
source = Path('Steps.lean').read_text(encoding="utf-8")
for old, new in [
    ('p ≤ j+9 → ∀ u', 'p ≤ j+10 → ∀ u'),
    ('10+l ≤ p :=', '11+l ≤ p :='),
    ('Costs hit (Closed hit A f 2) 6 :=', 'Costs hit (Closed hit A f 2) 5 :='),
    ('(hi : p ≤ 12)', '(hi : p ≤ 13)'),
    ('x ≠ y ∧ Own hit A', 'x = y ∧ Own hit A'),
]:
    if source.count(old) != 1:
        raise ValueError(old)
    Path('Changed.lean').write_text(source.replace(old, new), encoding="utf-8")
    trial = subprocess.run(['lean', '-j2', 'Changed.lean'], capture_output=True,
                           text=True, timeout=120)
    if (trial.returncode != 1 or 'Changed.lean:' not in trial.stdout
        or 'error' not in trial.stdout or 'unexpected token' in trial.stdout):
        raise SystemExit((trial.returncode, trial.stdout, trial.stderr))
    print("Rejected altered statement", new)
PY
)
