#!/usr/bin/env python3
"""Validate a completed Lean build's explicit axiom reports."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1] if len(sys.argv) > 1 else "lean_verification_results.txt").read_text()
root = Path(__file__).resolve().parent
build = (root / "verify.sh").read_text()
modules = re.search(r"^for f in (.*); do$", build, flags=re.M).group(1).split()
expected = sum(len(re.findall(r"^#print axioms\s+", (root / (m + ".lean")).read_text(), flags=re.M)) for m in modules)
found = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log, re.M)
allowed = {"propext", "Classical.choice", "Quot.sound"}
assert "error:" not in log and "sorryAx" not in log, "Unfinished or failed proof"
assert len(found) == expected, (len(found), expected)
assert len(set(name for name, _ in found)) == expected, "Duplicate printed theorem"
assert re.findall(r"^=== (\S+) ===$", log, re.M) == modules, "Missing module"
for name, axioms in found:
    assert set(filter(None, map(str.strip, axioms.split(",")))) <= allowed, (name, axioms)
main = {"TotalDomination.sharp_extremal_theorem", "TotalDomination.sharp_attainment",
        "TotalDomination.sharp_total_domination_upper"}
assert main <= {n for n, _ in found}, "Missing main theorem"
print(f"PASS: {len(modules)} modules; {len(found)} axiom reports; all dependencies permitted.")
