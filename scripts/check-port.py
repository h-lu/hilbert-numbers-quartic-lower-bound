#!/usr/bin/env python3
"""Reproduce source-only comparison for the proof-only snapshot.
Derived from the preserved historical scripts/check.py; no network or Lean run.
Non-Lean historical files are intentionally not checked here.
"""
from pathlib import Path
import hashlib
import json
import os
import re
os.chdir(Path(__file__).resolve().parents[1])

def check(ok, why):
    if not ok:
        raise SystemExit("FAIL " + str(why))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def inventory(path):
    pairs = [line.split("  ", 1) for line in Path(path).read_text().splitlines()]
    d = {name: value for value, name in pairs}
    check(len(d) == len(pairs), path)
    return d


def verify_hashes(path):
    for name, expected in inventory(path).items():
        check(sha(Path(name).read_bytes()) == expected, name)
    print("PASS", path)


def before_relocation(p):
    """Put the original declaration text back at each recorded source site."""
    text = p.read_text()
    moves = json.loads(Path("records/relocations.json").read_text())
    if str(p) not in moves:
        return text
    shared = Path("formalization/lean/QuarticHilbert/Definitions.lean").read_text().splitlines(True)
    header = "public import QuarticHilbert.Definitions\n"
    check(text.count(header) == 1, p)
    text = text.replace(header, "", 1)
    for name, start, length in moves[str(p)]:
        marker = f"-- See QuarticHilbert.Definitions for {name}.\n"
        check(text.count(marker) == 1, (p, name))
        part = "".join(shared[start - 1:start - 1 + length])
        check(re.search(r"(?m)^(?:noncomputable )?(def|abbrev|structure|theorem) " +
                        re.escape(name) + r"(?=[ {(]|$)", part), (p, name))
        text = text.replace(marker, part, 1)
    return text


def undo_headers(lean, *, vendor=False):
    # The unchanged baseline hash checks the entire remaining file byte for byte.
    if vendor:
        lean = lean.split(" -/\n", 1)[1]
    check(lean.startswith("module\n\n"), "missing ported header")
    lean = lean.removeprefix("module\n\n")
    lean = lean.replace("\n\n@[expose] public section", "", 1)
    lean = lean.replace("meta import Lean.Util.CollectAxioms\n", "")
    lean = lean.replace("meta import Lean.Elab.Command\n", "")
    return re.sub(r"(?m)^public import ", "import ", lean)


def check_baseline_lean():
    baseline = inventory("records/public-baseline.sha256")
    changed = []
    administrative = {".gitignore", "formalization/README.md",
                      "formalization/companion/prepare.sh",
                      "formalization/companion/lakefile.toml",
                      "formalization/companion/lake-manifest.json"}
    for name, expected in baseline.items():
        p = Path(name)
        if p.suffix != ".lean":
            continue
        check(p.is_file(), name)
        if sha(p.read_bytes()) == expected:
            continue
        if p.suffix != ".lean":
            check(name in administrative, name)
            continue
        original = before_relocation(p)
        if sha(original.encode()) == expected:
            continue
        original = undo_headers(original)
        if p.name in {"TrustAudit.lean", "PaperStatementAudit.lean"}:
            # These imports restore the pre-module view of actual theorem
            # bodies for the original isTheorem and isAxiom tests.
            expected_count = 82 if p.name == "TrustAudit.lean" else 4
            original, count = re.subn(r"(?m)^import all [\w.]+\n", "", original)
            check(count == expected_count, f"proof import list in {p}")
        if p.name == "TrustAudit.lean":
            original = original.replace("import QuarticIntegration\n",
                                        "import QuarticIntegration\nimport Lean.Util.CollectAxioms\n", 1)
        check(sha(original.encode()) == expected, f"unexpected proof change in {p}")
        changed.append(name)
    n = sum(k.endswith(".lean") for k in baseline)
    print(f"PASS historical Lean sources {n}, header ports {len(changed)}")


def check_vendor():
    d = json.loads(Path("records/upstream.json").read_text())
    root = Path("formalization/vendor")
    sources = {p.relative_to(root).as_posix() for p in root.rglob("*.lean")
               if ".lake" not in p.parts}
    check(set(d) == sources and len(d) == 38, "vendor closure")
    for name, (_, patched) in d.items():
        restored = undo_headers(before_relocation(root / name), vendor=True)
        check(sha(restored.encode()) == patched, name)
    print("PASS vendor modules", len(d), "patched upstream source hashes")
    moves = json.loads(Path("records/relocations.json").read_text())
    check(set(moves) <= set(inventory("records/public-baseline.sha256")) |
          {str(root / name) for name in d}, "relocation source")
    print("PASS", sum(map(len, moves.values())), "verbatim declarations from", len(moves), "files")


if __name__ == "__main__":
    verify_hashes("LEAN-SOURCES.sha256")
    verify_hashes("records/vendor.sha256")
    check_baseline_lean()
    check_vendor()
