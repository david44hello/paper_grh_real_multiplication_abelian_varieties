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
import RationalNoncrossingBasis

/-!
# Solution Module for `RationalNoncrossingBasisTarget`

Complete proof of `RationalNoncrossingBasisTarget.rational_noncrossing_sl2_invariant_basis`
from the `RationalNoncrossingBasis` library, using only Lean's standard foundations and zero
open proofs.
-/

@[expose] public section

namespace RationalNoncrossingBasisTarget

open scoped BigOperators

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
  intro catalanCount NoncrossingPairing alt2Form altTensor sl2TensorAct isSL2Invariant
  let e : RationalNoncrossingBasis.NoncrossingPairing m ≃ NoncrossingPairing :=
    { toFun := fun P => ⟨P.partner, P.hInvol, P.hNoFix, P.hNoncross⟩
      invFun := fun P => ⟨P.1, P.2.1, P.2.2.1, P.2.2.2⟩
      left_inv := fun P => by cases P; rfl
      right_inv := fun P => by rcases P with ⟨p, h1, h2, h3⟩; rfl }
  have hMain := RationalNoncrossingBasis.rational_noncrossing_sl2_invariant_basis m
  refine ⟨hMain.1, hMain.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm P w
    exact hMain.2.2.1 hm (e.symm P) w
  · intro P A hA
    exact hMain.2.2.2.1 (e.symm P) A hA
  · have hcomp : altTensor = (fun Q : RationalNoncrossingBasis.NoncrossingPairing m => Q.altTensor) ∘ e.symm :=
      rfl
    rw [hcomp]
    exact hMain.2.2.2.2.1.comp e.symm e.symm.injective
  · rw [Nat.card_congr e.symm]
    exact hMain.2.2.2.2.2.1
  · refine ⟨RationalNoncrossingBasis.sl2TensorInvSubspace m, fun _ => Iff.rfl, hMain.2.2.2.2.2.2.1, ?_⟩
    have hrange : Set.range altTensor =
        Set.range (fun Q : RationalNoncrossingBasis.NoncrossingPairing m => Q.altTensor) := by
      ext T
      constructor
      · rintro ⟨P, rfl⟩
        exact ⟨e.symm P, rfl⟩
      · rintro ⟨Q, rfl⟩
        exact ⟨e Q, rfl⟩
    rw [hrange]
    exact hMain.2.2.2.2.2.2.2

end RationalNoncrossingBasisTarget
