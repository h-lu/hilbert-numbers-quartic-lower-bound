"""Build the public, relocatable source archive and its SHA-256 manifest."""

from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


ROOT = Path(__file__).resolve().parent
NAME = "quartic-hilbert-preprint"
FILES = (
    "Makefile",
    "README.md",
    "bundle.py",
    "geometry-figure.tex",
    "paper.pdf",
    "paper.tex",
    "references.bib",
    "verification/check.py",
    "verification/diagnostics.py",
    "verification/replay.txt",
    "verification/requirements.txt",
)


def main():
    files = {name: (ROOT / name).read_bytes() for name in FILES}
    manifest = "".join(
        f"{sha256(content).hexdigest()}  {name}\n" for name, content in files.items()
    )
    files["SHA256SUMS"] = manifest.encode("ascii")
    staging = ROOT / "build"
    staging.mkdir(exist_ok=True)
    archive_path = staging / f"{NAME}.zip"
    with ZipFile(archive_path, "w") as archive:
        for name, content in sorted(files.items()):
            entry = ZipInfo(f"{NAME}/{name}", date_time=(2026, 12, 2, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, content, compress_type=ZIP_DEFLATED, compresslevel=9)
    (ROOT / "SHA256SUMS").write_bytes(files["SHA256SUMS"])
    archive_path.replace(ROOT / archive_path.name)
    print(f"Wrote {archive_path.name} with {len(files)} relative-path entries.")


if __name__ == "__main__":
    main()
