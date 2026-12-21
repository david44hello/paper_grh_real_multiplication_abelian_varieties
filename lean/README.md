<!-- Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE. -->
# Rational Noncrossing Basis of `SL(2, ℚ)`-Invariant Tensors (Lean 4.35.0)

Standalone Lean `v4.35.0` formalization of the classical rational noncrossing basis theorem for `SL(2, ℚ)`-invariant tensors in every even degree `2m` (`m : ℕ`, including `m = 0` with empty product equal to `1`), whose compared signature in `RegistryChallenge.lean` uses only Mathlib definitions and zero custom definitions (the supporting `RationalNoncrossingBasis` proof library uses its own internal helper definitions). It formalizes the multilinear specialization of the Rumer–Teller–Weyl (1932) basis theorem (building on Rumer 1932), matches the explicit Catalan dimension formula and rational tensor basis in Mihailovs (`arXiv:math/9712259`, §2, Lemma 2 and Theorem 1), and isolates the rational noncrossing basis step used in the proof of Theorem 3.6 of [*Generalized Riemann Hypothesis Proven for Abelian Varieties with Real Multiplication over Totally Real and CM Fields*](https://doi.org/10.5281/zenodo.25459804) (public `v1` edition `10.5281/zenodo.25459805`, lines `1036–1049`; identical passage in public `v2` edition `10.5281/zenodo.25468064`, lines `1035–1048`), building on the rational noncrossing basis library in the [public companion commit `886a1c3c`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/commit/886a1c3c8cd3868c784b0de08c9ab0868e82b2c5). All geometric and arithmetic claims of that paper are outside this package.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the proof structure, Mathlib dependencies, and independent checker details.

## How to Verify

From this `lean/` directory (with Lean `v4.35.0` via `elan` and Mathlib `v4.35.0` fetched):

```bash
bash scripts/check.sh
```

This checks:
1. `sha256sum -c FROZEN_STATEMENTS_SHA256SUMS` (frozen sources, claim map, axiom probe, and comparator configuration).
2. `python3 -B scripts/audit.py --scan` (zero forbidden constructs across all `.lean` files; sole intentional comparison placeholder in `RegistryChallenge.lean`).
3. `lake build RationalNoncrossingBasis RegistrySolution RegistryChallenge` (cold compilation in `module` mode).
4. `python3 -B scripts/audit.py` (`lake env lean PrintAxioms.lean`, confirming all 8 mapped declarations depend strictly on `[propext, Classical.choice, Quot.sound]`).

Expected final lines:

```text
PASS axiom audit (8 declarations, strictly within ['Classical.choice', 'Quot.sound', 'propext']).
PASS Build, source scan and mapped declaration audit.
```

## Independent Kernel Replay & Comparator

To replay the compiled `RationalNoncrossingBasis` proof library `.olean` modules through native `leanchecker` and full-export checkers:

```bash
bash scripts/kernel_replay.sh
```

`scripts/kernel_replay.sh` checks the `RationalNoncrossingBasis` proof library (`Defs.lean`, `BasisTheorem.lean`), whereas `lake comparator` (configured by `comparator.json`) checks the standalone wrapper pair `RegistryChallenge.lean` vs `RegistrySolution.lean`.

## Layout

- `RegistryChallenge.lean` — Zero-custom-definition pure-Mathlib target theorem `RationalNoncrossingBasisTarget.rational_noncrossing_sl2_invariant_basis` (sole intentional comparison placeholder).
- `RegistrySolution.lean` — Complete proof of `RationalNoncrossingBasisTarget.rational_noncrossing_sl2_invariant_basis` from `RationalNoncrossingBasis` (zero open proofs, standard axioms only).
- `comparator.json` — Comparator specification (`definition_names: []`, `enable_nanoda: true`, standard axioms only).
- `RationalNoncrossingBasis/` — Pure-Mathlib proof library (`Defs.lean`, `BasisTheorem.lean`).
- `CLAIM_MAP.tsv`, `PrintAxioms.lean`, `FROZEN_STATEMENTS_SHA256SUMS`, `formalization.yaml`, `WHAT_TO_READ.md`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
