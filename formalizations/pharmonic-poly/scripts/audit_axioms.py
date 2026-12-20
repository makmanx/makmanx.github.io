#!/usr/bin/env python3
"""Verify zero sorryAx and standard Lean axioms only across all exported theorems."""
import os
import re
import shutil
import subprocess
import sys

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_DECLS = [
    # Theorem A & Section 2/3 lemmas & remarks
    "PHarmonicPoly.TheoremA.theoremA_iff",
    "PHarmonicPoly.TheoremA.lemma_null_frame",
    "PHarmonicPoly.TheoremA.remark_sharpness_a",
    "PHarmonicPoly.TheoremA.remark_sharpness_b",
    "PHarmonicPoly.TheoremA.remark_sharpness_c",
    "PHarmonicPoly.TheoremA.remark_sharpness_d",
    "PHarmonicPoly.TheoremA.remark_distance_plane",
    "PHarmonicPoly.TheoremA.remark_distance_radial",
    # Corollaries 1.7 & 1.8 (Conjecture 1.1 / Lewis's Conjecture)
    "LewisContact.p_harmonic_polynomial_affine",
    "PHarmonicPoly.WeakPHarmonic.corollary_p_weak",
    "PHarmonicPoly.WeakPHarmonic.corollary_p_homogeneous",
    "PHarmonicPoly.WeakPHarmonic.corollary_smooth_infinite_order",
    "PHarmonicPoly.WeakPHarmonic.corollary_analytic_no_critical_points",
    # Section 4: Taylor term & Eikonal example
    "PHarmonicPoly.TaylorEikonal.corollary_taylor",
    "PHarmonicPoly.TaylorEikonal.example_eikonal_classification",
    "PHarmonicPoly.TaylorEikonal.example_eikonal_converse",
    "PHarmonicPoly.TaylorEikonal.example_eikonal_sharpness",
    # Section 5: Theorem B & Theorem C
    "PHarmonicPoly.TheoremB.theoremB_iff",
    "PHarmonicPoly.TheoremB.theoremB_eval_iff",
    "PHarmonicPoly.TheoremC.theoremC_solution_radial",
    "PHarmonicPoly.TheoremC.theoremC_iff",
    "PHarmonicPoly.TheoremC.theoremC_unique_on_ball",
]

repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
env = os.environ.copy()
elan_bin = os.path.expanduser("~/.elan/bin")
if elan_bin not in env.get("PATH", ""):
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

lake_bin = shutil.which("lake", path=env["PATH"]) or os.path.join(elan_bin, "lake")
audit_file = os.path.join(repo_root, "PHarmonicPoly", "Audit.lean")
proc = subprocess.run(
    [lake_bin, "env", "lean", audit_file],
    cwd=repo_root,
    env=env,
    capture_output=True,
    text=True,
    check=False,
)
if proc.returncode != 0:
    print("PHarmonicPoly/Audit.lean failed:\n", proc.stdout, proc.stderr, file=sys.stderr)
    sys.exit(proc.returncode)

deps = {}
pattern_deps = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.DOTALL)
for decl, body in pattern_deps.findall(proc.stdout):
    axioms = {a.strip() for a in body.split(",") if a.strip()}
    deps[decl] = axioms

pattern_none = re.compile(r"'([^']+)'\s+does not depend on any axioms")
for decl in pattern_none.findall(proc.stdout):
    deps[decl] = set()

missing = [d for d in EXPECTED_DECLS if d not in deps]
if missing:
    print("FAIL: Missing declarations in #print axioms output:", missing, file=sys.stderr)
    print("Parsed declarations:", sorted(deps.keys()), file=sys.stderr)
    sys.exit(1)

for d in EXPECTED_DECLS:
    axs = deps[d]
    if "sorryAx" in axs:
        print(f"FAIL: {d} depends on sorryAx!", file=sys.stderr)
        sys.exit(1)
    extra = axs - STANDARD_AXIOMS
    if extra:
        print(f"FAIL: {d} depends on non-standard axioms: {extra}", file=sys.stderr)
        sys.exit(1)


def strip_lean_comments(text: str) -> str:
    """Strip Lean -- line comments and nested /- ... -/ block comments preserving newlines."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_line = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            i += 1
        elif depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                in_line = True
                i += 2
            elif ch == "/" and nxt == "-":
                depth = 1
                i += 2
            else:
                out.append(ch)
                i += 1
    return "".join(out)


# Source-level scan for sorry / axiom / admit (outside comments)
for root, dirs, files in os.walk(repo_root):
    dirs[:] = [d for d in dirs if d not in {".lake", ".git", "__pycache__"}]
    for fn in sorted(files):
        if fn.endswith(".lean"):
            path = os.path.join(root, fn)
            with open(path, encoding="utf-8") as f:
                stripped = strip_lean_comments(f.read())
            for lineno, line in enumerate(stripped.splitlines(), 1):
                if re.search(r"\b(sorry|admit)\b", line) or re.match(r"^\s*axiom\b", line):
                    print(f"FAIL: Forbidden token at {path}:{lineno}: {line.strip()}", file=sys.stderr)
                    sys.exit(1)

print(f"PASS: All {len(EXPECTED_DECLS)} exported theorems verified with ZERO sorryAx and ONLY standard Lean axioms:")
for d in EXPECTED_DECLS:
    print(f"  - {d}: {sorted(deps[d])}")
