-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Rational Noncrossing `SL_2(ℚ)`-Invariant Basis Theorem

Defines, for every natural number `m` (including `m = 0` with the empty product equal to `1`),
noncrossing perfect matchings on `Fin (2 * m)`, the alternating `2`-form `alt2Form` on `ℚ^2`,
the pairwise alternating tensor `NoncrossingPairing.altTensor` in coefficient arrays
`(Fin (2 * m) → Fin 2) → ℚ`, the diagonal matrix action `sl2TensorAct` using the
`A (input) (output)` convention, and the independently defined universal `SL_2(ℚ)` fixed-point
subspace `sl2TensorInvSubspace m`.
-/

@[expose] public section

namespace RationalNoncrossingBasis

open scoped BigOperators

/-- The `m`-th Catalan number expressed as `1` for `m = 0` and
`Nat.choose (2 * m) m - Nat.choose (2 * m) (m - 1)` for `m ≥ 1`. -/
def sl2InvMultiplicity (m : ℕ) : ℕ :=
  if m = 0 then 1 else Nat.choose (2 * m) m - Nat.choose (2 * m) (m - 1)

/-- A noncrossing perfect matching on `Fin (2 * m)`: a fixed-point-free involution `partner`
such that no two arcs cross (`i < j < partner i → partner j < partner i`). -/
@[ext]
structure NoncrossingPairing (m : ℕ) where
  partner : Fin (2 * m) → Fin (2 * m)
  hInvol : ∀ i, partner (partner i) = i
  hNoFix : ∀ i, partner i ≠ i
  hNoncross : ∀ i j : Fin (2 * m), i < j → j < partner i → partner j < partner i

instance (m : ℕ) : Finite (NoncrossingPairing m) :=
  Finite.of_injective (fun P : NoncrossingPairing m => P.partner)
    (fun _ _ h => NoncrossingPairing.ext h)

/-- Canonical leading word of a noncrossing pairing `P`: `0` at every left endpoint
(`i < P.partner i`) and `1` at every right endpoint (`P.partner i < i`). -/
def NoncrossingPairing.leadingWord {m : ℕ} (P : NoncrossingPairing m) : Fin (2 * m) → Fin 2 :=
  fun i => if i < P.partner i then 0 else 1

/-- Standard `SL_2`-invariant alternating `2`-form on `ℚ^2` (`+1` on `(0, 1)`, `-1` on `(1, 0)`,
`0` on equal bits). -/
def alt2Form (a b : Fin 2) : ℚ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

/-- Pairwise alternating tensor `ω_P ∈ (ℚ^2)^{⊗ 2m}` attached to a noncrossing pairing `P`,
taking the product over increasing pairs `i < P.partner i` (the empty product equals `1`
when `m = 0`). -/
def NoncrossingPairing.altTensor {m : ℕ} (P : NoncrossingPairing m) :
    (Fin (2 * m) → Fin 2) → ℚ :=
  fun w => ∏ i : Fin (2 * m), if i < P.partner i then alt2Form (w i) (w (P.partner i)) else 1

/-- Diagonal action of `A : Matrix (Fin 2) (Fin 2) ℚ` on `(ℚ^2)^{⊗ 2m}` via the `A(input, output)`
contraction convention `(A · T)(w) = ∑ u, (∏ i, A (u i) (w i)) * T u`. -/
def sl2TensorAct {m : ℕ} (A : Matrix (Fin 2) (Fin 2) ℚ)
    (T : (Fin (2 * m) → Fin 2) → ℚ) : (Fin (2 * m) → Fin 2) → ℚ :=
  fun w => ∑ u : Fin (2 * m) → Fin 2, (∏ i : Fin (2 * m), A (u i) (w i)) * T u

/-- Universal `SL_2(ℚ)`-invariant subspace of `(ℚ^2)^{⊗ 2m}`, defined independently as the common
fixed-point space of all rational `2 × 2` matrices of determinant `1`. -/
def sl2TensorInvSubspace (m : ℕ) : Submodule ℚ ((Fin (2 * m) → Fin 2) → ℚ) where
  carrier := {T | ∀ A : Matrix (Fin 2) (Fin 2) ℚ, A.det = 1 → sl2TensorAct A T = T}
  add_mem' ha hb A hA := by
    funext w
    simp only [sl2TensorAct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (congrFun (ha A hA) w) (congrFun (hb A hA) w)
  zero_mem' A _ := by
    funext w
    simp [sl2TensorAct]
  smul_mem' r T ha A hA := by
    funext w
    simp only [sl2TensorAct, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ u : Fin (2 * m) → Fin 2, (∏ i : Fin (2 * m), A (u i) (w i)) * (r * T u)
          = r * ∑ u : Fin (2 * m) → Fin 2, (∏ i : Fin (2 * m), A (u i) (w i)) * T u := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      _ = r * T w := congrArg (r * ·) (congrFun (ha A hA) w)

end RationalNoncrossingBasis
