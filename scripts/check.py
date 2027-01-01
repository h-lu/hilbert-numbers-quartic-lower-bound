#!/usr/bin/env python3
"""Local source, dependency, provenance and metadata checks. No network access."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import tomllib

import yaml

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
os.environ["GIT_OPTIONAL_LOCKS"] = "0"
os.environ["GIT_ALLOW_PROTOCOL"] = "file"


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


def check_baseline():
    baseline = inventory("records/public-baseline.sha256")
    changed = []
    administrative = {".gitignore", "formalization/README.md",
                      "formalization/companion/prepare.sh",
                      "formalization/companion/lakefile.toml",
                      "formalization/companion/lake-manifest.json"}
    for name, expected in baseline.items():
        p = Path(name)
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
    print(f"PASS original files {len(baseline)}, Lean sources {n}, header ports {len(changed)}")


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


def walk():
    for parent, dirs, files in os.walk("."):
        dirs[:] = [d for d in dirs if d not in {".git", ".lake", ".agents", ".aws", ".codex"}
                   and not (parent == "." and d == "build")]
        for d in dirs:
            check(not (Path(parent) / d).is_symlink(), d)
        for name in files:
            p = Path(parent) / name
            check(p.is_file() and not p.is_symlink(), p)
            yield p


def check_files():
    n = size = longest = 0
    lean_paths = set()
    forbidden = {".olean", ".ilean", ".ir", ".trace", ".o", ".obj", ".bc",
                 ".a", ".dll", ".dylib", ".so", ".pyc"}
    for p in walk():
        data = p.read_bytes()
        size += len(data)
        check(p.suffix not in forbidden and p.name != ".gitmodules", p)
        check(not data.startswith(b"version https://git-lfs.github.com/spec/"), p)
        if p.suffix != ".lean":
            continue
        s = data.decode()
        n += 1
        lean_paths.add(str(p))
        count = data.count(b"\n") + int(bool(data) and not data.endswith(b"\n"))
        check(count <= 10000, p)
        longest = max(longest, count)
        check(re.match(r"\A(?:\s|/-(?![!\-]).*?-\/|--[^\n]*\n)*module\s", s, re.S), p)
        if p.name == "Challenge.lean":
            check(count <= 1000 and len(data) <= 102400, p)
            check(re.findall(r"(?m)^(?:public )?import (.+)$", s) == ["Mathlib"], p)
            check(s.count("sorry") == s.count(":= by sorry") == 25, p)
            print(f"Challenge {count} lines, {len(data)} bytes, readability warning above 300 lines")
        else:
            check(not re.search(r"\b(sorry(Ax)?|admit|native_decide|ofReduceBool)\b|"
                                r"(?m:^\s*(?:(?:private|public|protected)\s+)?axiom\s+)|"
                                r"(?m:^.*import\s+(?:all\s+)?Challenge\b)", s), p)
    check(lean_paths == {p for p in inventory("LEAN-SOURCES.sha256") if p.endswith(".lean")},
          "Lean source list")
    check(size < 500 * 1024 ** 2, size)
    licenses = [p.name for p in ROOT.iterdir() if re.fullmatch(
        r"(license|licence|copying|unlicense|ofl)(\.(md|markdown|txt))?", p.name, re.I)]
    check(licenses == ["LICENSE"], licenses)
    check(sha(Path("LICENSE").read_bytes()) ==
          "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30", "Apache license")
    print(f"PASS {n} Lean module headers, longest {longest} lines, source tree {size} bytes")


class UniqueLoader(yaml.SafeLoader):
    def construct_mapping(self, node, deep=False):
        keys = [k.value for k, _ in node.value]
        check("<<" not in keys and len(set(keys)) == len(keys), keys)
        return super().construct_mapping(node, deep=deep)


def check_metadata(schema):
    cfg = json.loads(Path("comparator.json").read_text())
    check(set(cfg) == {"challenge_module", "solution_module", "theorem_names",
                       "permitted_axioms"}, "Comparator keys")
    check(cfg["challenge_module"] == "Challenge" and cfg["solution_module"] == "Solution",
          "Comparator module names")
    check(cfg["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"],
          "permitted axioms")
    names = cfg["theorem_names"]
    rows = re.findall(r"\[`([\w.]+)`\]\(([^)]+)\)", Path("CORRESPONDENCE.md").read_text())
    check([k for k, _ in rows] == names and len(set(names)) == 25, "correspondence order")
    check(re.findall(r'"([\w.]+\.[\w.]+)"', Path("AuditTargets.lean").read_text()) == names,
          "axiom audit list")
    c = Path("Challenge.lean").read_text()
    for name, file in rows:
        start = "theorem " + name.rsplit(".", 1)[1] + " "
        decl = start + Path(file).read_text().split(start, 1)[1].split(" := by", 1)[0]
        check(decl + " := by sorry" in c, name)
    data = Path("formalization.yaml").read_bytes()
    check(len(data) <= 256 * 1024, "metadata size")
    m = yaml.load(data.decode(), Loader=UniqueLoader)
    if schema:
        import jsonschema
        jsonschema.validate(m, json.loads(Path(schema).read_text()))
        print("PASS upstream v0.4 JSON Schema", sha(Path(schema).read_bytes()))
    project = m["project"]
    check(m["version"] == "v0.4" and project["license"] == "Apache-2.0", "license/version")
    check(0 < len(project["name"]) <= 300 and 0 < len(project["description"]) <= 10000,
          "project name/description")
    check(project["authors"] and project["responsible_maintainers"], "provenance")
    check(m["classification"] == dict(arxiv=["math.DS"], msc2020=["34C07", "34C05", "37C27"]),
          "classification")
    check(m["sources"][0]["relationship"] == "formalizes" and "repository" not in m,
          "source-based development")
    check(m["review"]["status"] and all(item["method"] for item in m["automation"]["methods"]),
          "review or automation")
    for item in m["status"]["main_results"]:
        check((item["declaration"], item["file"]) in rows, item)
    print("PASS ordered declarations, correspondence, audit, metadata and licensing")


def check_deps(local):
    m = json.loads(Path("lake-manifest.json").read_text())
    entries = {p["name"]: p for p in m["packages"]}
    deps = json.loads(Path("records/dependencies.json").read_text())
    check(len(entries) == len(m["packages"]) == 11 and set(entries) == set(deps), "package set")
    cfg = tomllib.loads(Path("lakefile.toml").read_text())
    for direct in cfg["require"]:
        locked = entries[direct["name"]]
        check((direct["git"], direct["rev"]) == (locked["url"], locked["rev"]), direct)
    for name, p in entries.items():
        check(p["type"] == "git" and re.fullmatch(r"https://github.com/[\w.-]+/[\w.-]+", p["url"])
              and re.fullmatch(r"[0-9a-f]{40}", p["rev"]), p)
        if not local:
            continue
        directory = Path(".lake/packages", name)
        check(not directory.is_symlink(), directory)
        git = ["git", "-C", str(directory)]
        for ref, key in [("HEAD", p["rev"]), ("HEAD^{tree}", deps[name]["git_tree"])]:
            check(subprocess.check_output(git + ["rev-parse", ref], text=True).strip() == key, name)
        check(not subprocess.check_output(git + ["status", "--porcelain", "--untracked-files=normal"]),
              f"Modified package {name}")
        check(sha((directory / "LICENSE").read_bytes()) == deps[name]["license_sha256"], name)
        for root in ["Challenge", "Solution"]:
            check(not (directory / root).exists() and not (directory / f"{root}.lean").exists(),
                  f"Module collision in {name}")
    if local:
        math = Path(".lake/packages/mathlib")
        check((math / "lean-toolchain").read_bytes() == Path("lean-toolchain").read_bytes(), "Lean pin")
        for p in json.loads((math / "lake-manifest.json").read_text())["packages"]:
            entry = entries[p["name"]]
            check(all(p[k] == entry[k] for k in ["url", "rev", "name"]), p["name"])
    print("PASS 11 Git dependency pins" + (" and local trees, licenses, Mathlib closure" if local else ""))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", help="local upstream v0.4.schema.json file")
    parser.add_argument("--packages", action="store_true", help="also check installed Git trees")
    args = parser.parse_args()
    for path in ["SHA256SUMS", "FROZEN-STATEMENTS.sha256", "LEAN-SOURCES.sha256",
                 "records/vendor.sha256"]:
        verify_hashes(path)
    check_baseline()
    check_vendor()
    check_files()
    check_metadata(args.schema)
    check_deps(args.packages)
