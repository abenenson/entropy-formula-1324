"""Check the ordered reports from Verify.lean against the paper's table."""
import re
import sys
from pathlib import Path

source = Path("Verify.lean").read_text(encoding="utf-8")
names = re.findall(r"^#print axioms (\S+)$", source, re.M)
paper = Path("paper/entropy-formula-1324.tex").read_text(encoding="utf-8")
table = paper.split(r"\begin{tabular}")[-1].split(r"\end{tabular}")[0]
labels = re.findall(r"\\texttt\{([^}]+)\}", table.replace(r"\_", "_"))
if len(names) != 61 or len(set(names)) != len(names) or len(names) != len(labels):
    sys.exit("Incomplete verification list")
for name, label in zip(names, labels):
    if not name.endswith("." + label):
        sys.exit(f"Table entry {label} does not match {name}")

allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = []
output = sys.stdin.read()
print(output, end="")
# Lean may wrap long axiom lists after a comma.
for line in re.sub(r",\n[ \t]+", ", ", output).split("\n"):
    if not line.strip():
        continue
    report = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line.strip())
    if not report or not set(report[2].split(", ")) <= allowed:
        sys.exit(f"Unexpected axiom report: {line.strip()}")
    seen.append(report[1])
if seen != names:
    sys.exit("Missing, duplicated or out-of-order axiom reports")
print(f"Checked {len(names)} declarations from the paper.")
