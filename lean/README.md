# Joint Sato–Tate, Strong Tate and the Generalized Riemann Hypothesis for Abelian Varieties with Real Multiplication — Lean 4 Formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties).

This directory contains a Lean 4 formalization covering all main results of the paper: quantitative joint Sato–Tate equidistribution over every finite extension `D / F`, the strong Tate conjecture in every codimension and open half-plane `Re u > 1 / 2` nonvanishing for pure tensor subquotients, and completed `L`-function holomorphy (apart from exact invariant poles at `0` and `1`) and GRH over `F` for symmetric powers, pairwise Rankin–Selberg products, and finite Artin twists through totally real or CM Galois extensions on factors with geometric endomorphism algebra equal to their given real field. Every genuine cited external input is declared as an explicit named structure hypothesis (zero custom axioms, zero `native_decide`).

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the exact scope, external inputs, proof architecture, and verification record.

## How to verify

Install Lean 4 (`v4.35.0`, matching `lean-toolchain`) and run from `lean/`:

```bash
./scripts/check.sh
```

Expected final lines:

```text
PASS Published AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
