#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version | grep -F 'version 4.33.1'
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp formal/Steps.lean formal/expected.txt formal/Reductions.lean formal/expected-reductions.txt "$work/"
(
  cd "$work"
  export LEAN_PATH="$work"
  lean -j2 -o Steps.olean Steps.lean | tee axioms.txt
  diff -u expected.txt axioms.txt
  leanchecker --fresh -v Steps | tee replay.txt
  grep -Fqx 'replaying Steps with --fresh' replay.txt
  lean -j2 -DwarningAsError=true -o Reductions.olean Reductions.lean | tee reduction-axioms.txt
  diff -u expected-reductions.txt reduction-axioms.txt
  leanchecker --fresh -v Reductions | tee replay-reductions.txt
  grep -Fqx 'replaying Reductions with --fresh' replay-reductions.txt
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
source = Path('Reductions.lean').read_text(encoding="utf-8")
for old, new in [
    ('(3*m) := by', '(3*m+1) := by'),
    ('ts.length ≤ k-1', 'ts.length ≤ k-2'),
    ('(n ≤ 14 → absent ≤ 1)', '(n ≤ 14 → absent = 0)'),
    ('cost = 2*p+1 ∧ z', 'cost = 2*p+2 ∧ z'),
    ('p ≤ 12 → extra = 0 → 2 ≤ L', 'p ≤ 13 → extra = 0 → 2 ≤ L'),
    ('(s,h) = (4,1)', '(s,h) = (4,0)'),
    ('d = 5 → j = 2 ∧ 14 ≤ p', 'd = 5 → j = 2 ∧ 15 ≤ p'),
    ('z = min cap (x+y)', 'z = min cap (x+y+1)'),
    ('loss ≤ x+y ↔', 'loss < x+y ↔'),
]:
    if source.count(old) != 1:
        raise ValueError(old)
    Path('Changed.lean').write_text(source.replace(old, new), encoding='utf-8')
    trial = subprocess.run(['lean', '-j2', 'Changed.lean'], capture_output=True,
                           text=True, timeout=120)
    text = trial.stdout + trial.stderr
    if (trial.returncode != 1 or 'Changed.lean:' not in text or 'error' not in text
        or any(bad in text for bad in ['unexpected token', 'unknown identifier',
                                       'unknown constant', 'timeout', 'heartbeat'])):
        raise SystemExit((trial.returncode, text))
    print("Rejected altered reduction", new)
PY
)
