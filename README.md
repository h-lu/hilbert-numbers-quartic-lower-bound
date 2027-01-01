# A Quartic Lower Bound for Hilbert Numbers via Nested Limit Cycles

[![Lean verification](https://github.com/h-lu/hilbert-numbers-quartic-lower-bound/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/hilbert-numbers-quartic-lower-bound/actions/runs/47727601704)

**Formalization scope:** Theorem 1.1 and the separate degree-78 example; main Lean proof checks and 25 exact historical official preflight targets passed. Registry submission is pending. [verification run 1](https://github.com/h-lu/hilbert-numbers-quartic-lower-bound/actions/runs/47727601704) · [verification run 2](https://github.com/h-lu/hilbert-numbers-quartic-lower-bound/actions/runs/51917259558).

**Haibo Lu, Mingkang Ni, and Limeng Wu · 2 December 2026**

**Version 1.1.0** · Revised historical context, proof exposition, and reproducibility notes.

[Preprint PDF](paper.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24739282) · [Lean 4 formalization](formalization/README.md) · [Reproduction](#read-and-reproduce)

**Main result:** a two-edge construction gives a quartic lower bound for nested hyperbolic limit cycles in a single period annulus. Theorem 1.1 and the separate degree-78 example are covered by the Lean 4 formalization. This is a lower bound for Hilbert’s 16th problem.

## Result

For each integer degree $D \ge 78$, set $m=\lfloor(D-6)/12\rfloor$ and $n=\lfloor m^2/28\rfloor$. The paper constructs a real planar polynomial vector field of exact degree $D$ with rational coefficients and at least $2n^2$ nested hyperbolic limit cycles. This bound is asymptotic to $D^4/8{,}128{,}512$. The cycles bifurcate simultaneously from regular ovals of one period annulus.

The all-degree theorem has an analytic proof. The separate degree-78 example verifies three cycles by combining an exact finite certificate with the analytic persistence argument. The numerical diagnostics do not prove the all-degree theorem.

## Read and reproduce

- [Preprint PDF](paper.pdf) · [LaTeX](paper.tex)
- [Exact finite certificate](verification/check.py) · [Independent diagnostics](verification/diagnostics.py) · [Expected output](verification/replay.txt)

Use Python 3, the listed Python dependencies, GNU Make, pdfLaTeX and BibTeX. From the repository root:

```sh
python3 -m pip install -r verification/requirements.txt
make verify
make pdf replay
```

## Lean 4 formalization

The [Lean source and reproduction guide](formalization/README.md) cover Theorem 1.1 and the separate degree-78 example. [Lean proof checks](https://github.com/h-lu/hilbert-numbers-quartic-lower-bound/actions/workflows/lean.yml) rebuild the proof and replay both results.

## Suggested citation

Haibo Lu, Mingkang Ni, and Limeng Wu. *A Quartic Lower Bound for Hilbert Numbers via Nested Limit Cycles*. Preprint, 2 December 2026.

## Licenses

Project-authored Lean and reproducibility code is licensed under Apache-2.0. The paper retains CC BY 4.0. See [the licensing guide](LICENSING.md) for the scope and third-party notices.
