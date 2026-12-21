# Rational noncrossing basis of `SL(2, ℚ)`-invariant tensors in all even degrees

This is a standalone, source-based Lean 4 (`v4.35.0`) formalization of the classical rational noncrossing basis theorem for `SL(2, ℚ)`-invariant tensors in every even degree `2m` (`m : ℕ`, explicitly including `m = 0` with empty product equal to `1`). The compared statement uses only targeted Mathlib definitions, zero custom definitions (`definition_names: []`), zero external premises, and zero custom axioms. No priority or novelty claim is made.

## Mathematical Statement

For every natural number `m`, consider rational coefficient arrays `(Fin (2 * m) → Fin 2) → ℚ` indexed by binary words of length `2m`. A noncrossing perfect matching on `Fin (2 * m)` is a fixed-point-free involution `partner` with no crossing arcs (`i < j < partner i → partner j < partner i`). Attaching the alternating `2`-form (`+1` on `01`, `-1` on `10`, `0` on equal bits) within each matched pair `i < partner i` and multiplying over all arcs defines a tensor `altTensor P` (for `m = 0`, the empty product equals `1`). Under the diagonal matrix action contracting with `A(input, output)` — whose universal fixed-point space over all determinant-one rational `2 × 2` matrices coincides with column contraction because transposition permutes `SL(2, ℚ)` — Lean proves unconditionally that:

- `(m + 1) * catalanCount = Nat.choose (2 * m) m` and `0 < catalanCount`;
- at `m = 0`, `altTensor P w = 1` for the unique pairing and unique empty word;
- every `altTensor P` is fixed by every rational `2 × 2` matrix of determinant `1`;
- the family `altTensor` is linearly independent over `ℚ`;
- `Nat.card NoncrossingPairing = catalanCount`;
- the independently characterized universal `SL(2, ℚ)` fixed-point subspace `V` (`∀ T, T ∈ V ↔ ∀ A, A.det = 1 → sl2TensorAct A T = T`) exists as a `ℚ`-submodule, has dimension `Module.finrank ℚ V = catalanCount`, and satisfies `Submodule.span ℚ (Set.range altTensor) = V`.

## Classical Provenance and Paper Connection

This entry formalizes a classical invariant-theory basis theorem (source-based, no priority claim):

1. **Georg Rumer (1932)**, *Zur Theorie der Spinvalenz*, *Nachr. Ges. Wiss. Göttingen*, Math.-Phys. Kl., pp. 337–341 (especially p. 338, note 3) — earlier announcement of the noncrossing pairing prescription, deferring the proof of completeness and independence.
2. **G. Rumer, E. Teller, and H. Weyl (1932)**, *Eine für die Valenztheorie geeignete Basis der binären Vektorinvarianten*, *Nachr. Ges. Wiss. Göttingen*, Math.-Phys. Kl., pp. 499–504 — classical noncrossing basis theorem (spanning, linear independence, and general counting recurrence); this entry formalizes its multilinear specialization over `ℚ`.
3. **Aleksandrs Mihailovs**, [*Tensor decompositions for SL(2) and outerplanar graphs*](https://arxiv.org/abs/math/9712259) (`arXiv:math/9712259`, §2, Lemma 2 for the explicit Catalan dimension formula, and Definition 1, (26)–(27), Theorem 1 for the explicit characteristic-zero tensor basis, specialized here to `ℚ` and `2m` slots). While Mihailovs computes the invariant dimension via characters, Lean derives the dimension upper bound directly in coordinates via weight-zero support, a unipotent kernel constraint, adjointness, `[D, U] = #1 - #0`, and rank-nullity.
4. **Dave Goel**, [*Generalized Riemann Hypothesis Proven for Abelian Varieties with Real Multiplication over Totally Real and CM Fields*](https://doi.org/10.5281/zenodo.25459804) (Concept DOI `10.5281/zenodo.25459804`; public `v1` edition `10.5281/zenodo.25459805`, lines `1036–1049`; identical passage in public `v2` edition `10.5281/zenodo.25468064`, lines `1035–1048`), proof of Theorem 3.6 — use of this rational noncrossing basis theorem in that proof. The proof library reuses the rational noncrossing pairing definitions and unconditional coordinate proof from the [public companion commit `886a1c3c`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/commit/886a1c3c8cd3868c784b0de08c9ab0868e82b2c5) and combines its two basis statements into one standalone target whose compared signature uses zero custom definitions.

**Excluded scope:** Only the even-degree rational invariant-theory basis theorem above is included. Odd-degree statements, rational-to-geometric transfer, cycle comparisons, prime estimates, Sato–Tate, Strong Tate, and the Generalized Riemann Hypothesis are strictly outside this entry.

## What Is in This Repository

- `lean/RegistryChallenge.lean` — Standalone zero-custom-definition pure-Mathlib target theorem `RationalNoncrossingBasisTarget.rational_noncrossing_sl2_invariant_basis` (sole intentional comparison placeholder).
- `lean/RegistrySolution.lean` — Complete proof of `RationalNoncrossingBasisTarget.rational_noncrossing_sl2_invariant_basis` (zero open proofs, standard axioms only).
- `lean/RationalNoncrossingBasis/` — Two-module proof library (`Defs.lean`, `BasisTheorem.lean`).
- `lean/WHAT_TO_READ.md` — Audit reading guide and proof overview.
- `lean/README.md` — Build and verification instructions.
- `lean/formalization.yaml`, `lean/comparator.json`, `lean/CLAIM_MAP.tsv`, `lean/PrintAxioms.lean`, `lean/scripts/`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
