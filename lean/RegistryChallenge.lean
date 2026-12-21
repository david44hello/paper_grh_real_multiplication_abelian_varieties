-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Rational Noncrossing Basis of `SL_2(ℚ)`-Invariant Tensors in All Even Degrees

Zero-custom-definition (`definition_names: []`) standalone pure-Mathlib specification of the
full rational noncrossing basis theorem for `SL_2(ℚ)`-invariant tensors of every even degree
`2 * m` (`m : ℕ`, explicitly including `m = 0` with empty product equal to `1`) over `ℚ`,
represented as coefficient arrays `(Fin (2 * m) → Fin 2) → ℚ` indexed by binary words of
length `2 * m`.

## Provenance and Attribution (Source-Based Formalization)

This is a source-based formalization of a classical invariant-theory basis theorem (no priority
or novelty claim is made):

1. Georg Rumer (1932), *Zur Theorie der Spinvalenz*, *Nachr. Ges. Wiss. Göttingen*,
   Math.-Phys. Kl., pp. 337–341 (especially p. 338, note 3) — earlier announcement of the
   noncrossing pairing prescription.
2. G. Rumer, E. Teller, and H. Weyl (1932), *Eine für die Valenztheorie geeignete Basis der
   binären Vektorinvarianten*, *Nachr. Ges. Wiss. Göttingen*, Math.-Phys. Kl., pp. 499–504 —
   multilinear specialization of the binary vector-invariant basis theorem.
3. Aleksandrs Mihailovs, *Tensor decompositions for `SL(2)` and outerplanar graphs*
   (`arXiv:math/9712259`, §2, Definition 1, (26)–(27), Lemma 2, Theorem 1) — explicit
   characteristic-zero tensor basis account (specialized here to `ℚ` and slot count `2 * m`).
4. Dave Goel, *Generalized Riemann Hypothesis Proven for Abelian Varieties with Real
   Multiplication over Totally Real and CM Fields* (Zenodo Concept DOI
   `10.5281/zenodo.25459804`), proof of Theorem 3.6 — use of this rational noncrossing basis
   theorem inside that paper. All geometric and arithmetic conclusions of Theorem 3.6 remain
   outside this entry.

## Definitions and Scope

- A noncrossing pairing on `Fin (2 * m)` is a fixed-point-free involution `partner` such that
  no two arcs cross (`i < j < partner i → partner j < partner i`).
- Each pairing produces an alternating tensor by multiplying, once per arc `i < partner i`,
  the alternating `2`-form (`+1` on `(0, 1)`, `-1` on `(1, 0)`, `0` on equal bits). At `m = 0`
  the empty product evaluates to `1`.
- The matrix action contracts with `A (u i) (w i)` (`A(input, output)` convention); since
  transposition permutes determinant-one matrices, the universal fixed-point subspace agrees
  with the column-contraction convention.
- The invariant space `V` is characterized independently by universal invariance under every
  rational `2 × 2` matrix of determinant `1` (never defined as the span, and with no external
  dimension-upper-bound hypothesis).
-/

@[expose] public section

namespace RationalNoncrossingBasisTarget

open scoped BigOperators

/-- Full rational noncrossing basis theorem for `SL_2(ℚ)`-invariant tensors in all even degrees
`2 * m` (`m : ℕ`, explicitly including `m = 0` with empty product equal to `1`).

Proves simultaneously:
1. the Catalan arithmetic identity `(m + 1) * catalanCount = Nat.choose (2 * m) m` and
   positivity `0 < catalanCount`;
2. at `m = 0`, the empty-product tensor evaluates identically to `1`;
3. every noncrossing pairing tensor is invariant under every `A : Matrix (Fin 2) (Fin 2) ℚ`
   with `A.det = 1`;
4. the family of noncrossing pairing tensors is linearly independent over `ℚ`;
5. the cardinality of all noncrossing pairings equals `catalanCount`;
6. the independently characterized universal `SL_2(ℚ)` fixed-point subspace `V` exists as a
   `ℚ`-submodule, has dimension `Module.finrank ℚ V = catalanCount`, and is spanned by the
   noncrossing pairing tensors. -/
theorem rational_noncrossing_sl2_invariant_basis (m : ℕ) :
    let catalanCount : ℕ :=
      if m = 0 then 1 else Nat.choose (2 * m) m - Nat.choose (2 * m) (m - 1)
    let NoncrossingPairing : Type :=
      { partner : Fin (2 * m) → Fin (2 * m) //
        (∀ i, partner (partner i) = i) ∧
        (∀ i, partner i ≠ i) ∧
        (∀ i j : Fin (2 * m), i < j → j < partner i → partner j < partner i) }
    let alt2Form : Fin 2 → Fin 2 → ℚ :=
      fun a b => if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0
    let altTensor : NoncrossingPairing → ((Fin (2 * m) → Fin 2) → ℚ) :=
      fun P w => ∏ i : Fin (2 * m), if i < P.1 i then alt2Form (w i) (w (P.1 i)) else 1
    let sl2TensorAct : Matrix (Fin 2) (Fin 2) ℚ → ((Fin (2 * m) → Fin 2) → ℚ) →
        ((Fin (2 * m) → Fin 2) → ℚ) :=
      fun A T w => ∑ u : Fin (2 * m) → Fin 2, (∏ i : Fin (2 * m), A (u i) (w i)) * T u
    let isSL2Invariant : ((Fin (2 * m) → Fin 2) → ℚ) → Prop :=
      fun T => ∀ A : Matrix (Fin 2) (Fin 2) ℚ, A.det = 1 → sl2TensorAct A T = T
    (m + 1) * catalanCount = Nat.choose (2 * m) m ∧
    0 < catalanCount ∧
    (m = 0 → ∀ (P : NoncrossingPairing) (w : Fin (2 * m) → Fin 2), altTensor P w = 1) ∧
    (∀ (P : NoncrossingPairing) (A : Matrix (Fin 2) (Fin 2) ℚ),
      A.det = 1 → sl2TensorAct A (altTensor P) = altTensor P) ∧
    LinearIndependent ℚ altTensor ∧
    Nat.card NoncrossingPairing = catalanCount ∧
    (∃ V : Submodule ℚ ((Fin (2 * m) → Fin 2) → ℚ),
      (∀ T, T ∈ V ↔ isSL2Invariant T) ∧
      Module.finrank ℚ V = catalanCount ∧
      Submodule.span ℚ (Set.range altTensor) = V) := by
  sorry

end RationalNoncrossingBasisTarget
