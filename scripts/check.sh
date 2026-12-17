#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build
audit="$(lake env lean -DwarningAsError=true Audit.lean)"
printf '%s\n' "$audit"
printf '%s\n' "$audit" | python3 -c '
from pathlib import Path
import re
import sys

expected = set(re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M))
reports = re.findall(
    r"^'\''([^'\'']+)'\'' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
    sys.stdin.read(),
    re.M,
)
if len(reports) != len(expected) or {name for name, _ in reports} != expected:
    sys.exit("The axiom audit did not report every listed declaration exactly once.")

allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in reports:
    axioms = {part.strip() for part in raw.split(",") if part.strip()}
    if axioms - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(axioms - allowed)}")
print(f"{len(reports)} declaration audits passed.")
'
python3 scripts/replay.py
