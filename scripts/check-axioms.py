#!/usr/bin/env python3
"""Audit every listed theorem against the project's permitted logical foundations."""
from pathlib import Path
import re
import subprocess
import sys

audit = Path("Proof/Audit.lean")
expected = set(re.findall(r"^#print axioms (\S+)$", audit.read_text(), re.M))
result = subprocess.run(["./scripts/lean", str(audit)], capture_output=True, text=True)
if result.returncode:
    sys.exit(result.stdout + result.stderr)
found = set()
foundations = set()
for line in re.split(r"\n(?=')", result.stdout.strip()):
    line = " ".join(line.split())
    match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
    if not match:
        sys.exit(f"Unrecognized Lean audit result: {line}")
    found.add(match[1])
    if match[2]:
        foundations.update(match[2].split(", "))
if found != expected or foundations - {"propext", "Classical.choice", "Quot.sound"}:
    sys.exit(f"Unexpected axiom audit: declarations {found ^ expected}, foundations {foundations}")
print(f"Audited {len(found)} declarations. Foundations: {', '.join(sorted(foundations))}.")
