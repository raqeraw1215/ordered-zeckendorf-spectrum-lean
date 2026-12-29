"""Validate a saved #print axioms transcript against this checkout."""
from collections import Counter
from pathlib import Path
import re
import sys


root = Path(__file__).resolve().parents[1]
log = Path(sys.argv[1]) if len(sys.argv) > 1 else root / "logs/axioms.log"
allowed = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def read(p):
    return p.read_text(encoding="utf-8-sig")


names = re.findall(r"^#print axioms (\S+)$", read(root/"Audit.lean"), re.M)
check(names and len(names) == len(set(names)), "Missing or duplicate audit targets")
expected = set()
for p in sorted((root/"Ordered").glob("*.lean")):
    code = read(p)
    check(not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", code),
          f"Review proof shortcut or unsafe declaration in {p.name}")
    ns = "Ordered.Upstream." if p.stem == "Upstream" else "Ordered."
    for target in re.findall(r"^(?:@\[simp\] )?(?:theorem |noncomputable def )(\S+)", code, re.M):
        expected.add(ns + target)
check(set(names) == expected, f"Audit target mismatch: {set(names) ^ expected}")
lines = read(log).strip().splitlines()
check(len(lines) == len(names), f"{len(lines)} output lines for {len(names)} targets")
counts = Counter()
for line, name in zip(lines, names):
    m = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                     line)
    check(m and m[1] == name, f"Unexpected output for {name}: {line}")
    deps = set(m[2].split(", ")) if m[2] else set()
    check(deps <= allowed, f"{name} has unexpected dependencies: {deps - allowed}")
    counts[tuple(sorted(deps))] += 1
print(f"Checked {len(names)} declarations from Audit.lean.")
for deps, n in sorted(counts.items()):
    print(f"{n:3d}  {', '.join(deps) if deps else 'no axioms'}")
print("No additional axioms.")
