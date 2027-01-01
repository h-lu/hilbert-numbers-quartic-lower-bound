# Palomar proof-only provenance repair

This branch preserves precisely the 25 declarations, comparator configuration, Lean sources, build inputs and mathematical manuscript in the prior official mechanical preflight of [commit 368643b76e43d5f9e4b13e59b9ec5189b29e31fa](https://github.com/h-lu/hilbert-numbers-quartic-lower-bound/tree/368643b76e43d5f9e4b13e59b9ec5189b29e31fa), [run 51917259558](https://github.com/h-lu/hilbert-numbers-quartic-lower-bound/actions/runs/51917259558). The current snapshot restores source provenance documentation; it needs a fresh exact-commit preflight and editorial review before registration. No approval of the new snapshot is claimed.

- [Current provenance and source comparison](REUSE.md), [portable port check](scripts/check-port.py) and [recorded output](records/PORT-CHECK.txt).
- [Comparator targets and paper correspondence](CORRESPONDENCE.md).
- [Restored historical input hashes and relocation records](records/public-baseline.sha256) with the full original baseline pinned to [a3fe6887b27a547a40d2e50be282d5e966fe9196](https://github.com/h-lu/hilbert-numbers-quartic-lower-bound/tree/a3fe6887b27a547a40d2e50be282d5e966fe9196).
- Root README, SHA256SUMS, preprint archive and related verification materials have been restored unchanged from the historical release for cross-checking, not represented as a new result. The historic README describes its original release and does not certify the present branch.

Run `python3 -B scripts/check-port.py`, `sha256sum -c FROZEN-STATEMENTS.sha256`, `sha256sum -c LEAN-SOURCES.sha256`, and `sha256sum -c FILES.sha256` from this snapshot. The provenance-only check reverses the original definition relocations and visibility changes; it is not a replacement for the official mechanical verification.

Paper terms CC BY 4.0; original Lean Apache-2.0; all third-party licenses and authors retained. The owner authorizes the project-authored build metadata, source-check code and explanatory files under Apache-2.0. No mathematical changes or changes to third-party terms.
