# Lean 4 formalization of the quartic lower bound

[Paper](../paper.pdf) · [Theorem 1.1](companion/PaperMain.lean) · [Degree-78 example](companion/FiniteAppendix.lean) · [Independent statement check](companion/PaperStatementAudit.lean)

The formalization proves the existence of a real planar polynomial field of each exact integer degree $D\ge78$ with the number of nested hyperbolic limit cycles given in Theorem 1.1. The cycles belong to the same field for each sufficiently small positive real perturbation parameter. The paper-shaped statement check also derives the lower bound for the unrestricted Hilbert number. The degree-78 result separately certifies three simultaneous cycles.

The auxiliary construction parameters can be chosen as positive rationals; the perturbation parameter still ranges over a real interval. The formalization does not claim the stronger all-real version of the auxiliary parameter choices in Section 5.2.

## Reproduce

With [Elan](https://github.com/leanprover/elan), Git and Bash installed, run from the repository root:

~~~bash
bash formalization/check.sh
~~~

The project pins Lean 4.36.0 and its Lake dependencies. The first run downloads the dependencies and Mathlib's build cache. The script builds the packages, rejects unexpected proof axioms (including `sorryAx`), checks the paper-shaped statement, and replays the main and finite-example modules with `leanchecker`. GitHub Actions runs this same entry point.

The upstream dynamics code is fetched at a pinned revision. Its [Apache-2.0 license](companion/LICENSE.upstream) and the [compatibility patch](companion/lean-4.36.patch) are included. See [the dependency and reuse notes](GITHUB-REUSE.md) for provenance. The optional upstream experiments described there are not part of this repository's CI.
