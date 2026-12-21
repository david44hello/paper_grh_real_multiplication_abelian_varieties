-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import RMSatoTate.Defs.Analytic
public import RMSatoTate.Defs.Bridges
public import RMSatoTate.Defs.Core

/-!
# Section 4 Arithmetic Bridges (Remark 4.2 and Theorem 4.1)

**Bridge A3 (`theorem_4_1_pairing_line_and_brauer_local_bridge_proof`):**
1. **Remark 4.2 Determinant/Tate-Twist Cancellation:**
   - Proves `symAltPair m` is symmetric in both slots (`Sym^m(ℂ²) ⊗ Sym^m(ℂ²)`) and nonzero
     (`symAltPair m (fun _ => 0) (fun _ => 1) = (m! : ℂ) ≠ 0`).
   - Proves `tensorPairAct m A (c • A) (symAltPair m) = (A.det ^ m * c ^ m) • symAltPair m`.
   - Proves Tate-twist cancellation: when `A.det ≠ 0`,
     `tateTwistedPairAct m A c (symAltPair m) = (c ^ m) • symAltPair m`.
   - Identifies the `Γ`-invariant subspace `PairingLineGeomInvSubspace P q R₁` (along a surjection
     `q : Γ →* P.GalP'`) literally with `P.twistHomSubspace` (hence equal `finrank = P.twistHomDim`).
2. **Theorem 4.1 Local Brauer Euler-Factor & Global Epsilon Induction:**
   - Proves `brauerCosetCharSum B b g = (|subJ b|⁻¹) * ∑_{x ∈ GalH'} ...` directly from
     abelian invariance of 1D characters `B.charJ b`.
   - Deduces the exact `m`-th local log-Euler coefficient identity from `B.hBrauerChar`, the
     exact signed local and finite-set Euler-factor products on `Re u > 1` (original and dual),
     shifted global matches `B.Λ = L.q_loc * L.L_incomplete_shifted` (and dual) from supplied
     convergence along `exhaust`, and the global epsilon equality
     `∏_{v ∈ S_places} eps_target_loc v u = B.ε u` from the supplied product-1 law
     `hGlobalConstProd`, `hLocalEpsInd`, and `hFactorEpsProd`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace RMSatoTate.Proofs

open RMSatoTate.Defs

/-! ### Part 1: Remark 4.2 Determinant/Tate-Twist Cancellation on `symAltPair m` -/

private lemma symAltPair_symm_left (m : ℕ) (τ : Equiv.Perm (Fin m)) (u v : Fin m → Fin 2) :
    symAltPair m (u ∘ τ) v = symAltPair m u v := by
  unfold symAltPair
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => by
    simp [Function.comp_apply, Equiv.Perm.mul_apply]

private lemma symAltPair_symm_right (m : ℕ) (τ : Equiv.Perm (Fin m)) (u v : Fin m → Fin 2) :
    symAltPair m u (v ∘ τ) = symAltPair m u v := by
  unfold symAltPair
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
  simpa [Function.comp_apply, Equiv.Perm.mul_apply] using
    Equiv.prod_comp τ fun i => alt2FormC (u (σ (τ⁻¹ i))) (v i)

private lemma symAltPair_eval_zero_one (m : ℕ) :
    symAltPair m (fun _ => 0) (fun _ => 1) = (Nat.factorial m : ℂ) := by
  unfold symAltPair
  have hTerm : (∏ _ : Fin m, alt2FormC (0 : Fin 2) (1 : Fin 2)) = 1 :=
    Finset.prod_eq_one fun _ _ => by simp [alt2FormC]
  simp only [hTerm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_perm, Fintype.card_fin]

private lemma sum_alt2FormC_mul (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2) :
    ∑ a : Fin 2, ∑ b : Fin 2, A a x * A b y * alt2FormC a b = A.det * alt2FormC x y := by
  fin_cases x <;> fin_cases y <;>
    simp [Fin.sum_univ_two, alt2FormC, Matrix.det_fin_two] <;> ring

private lemma tensorPairAct_symAltPair (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :
    tensorPairAct m A (c • A) (symAltPair m) = (A.det ^ m * c ^ m) • symAltPair m := by
  funext u v
  simp only [tensorPairAct, symAltPair, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  calc
    ∑ u' : Fin m → Fin 2, ∑ v' : Fin m → Fin 2,
        (∏ i : Fin m, A (u' i) (u i)) * (∏ j : Fin m, (c • A) (v' j) (v j)) *
          ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, alt2FormC (u' (σ i)) (v' i)
        = ∑ σ : Equiv.Perm (Fin m), ∑ u' : Fin m → Fin 2, ∑ v' : Fin m → Fin 2,
            (∏ i : Fin m, A (u' i) (u i)) * (∏ j : Fin m, (c • A) (v' j) (v j)) *
              (∏ i : Fin m, alt2FormC (u' (σ i)) (v' i)) := by
          simp_rw [Finset.mul_sum]
          trans (∑ u' : Fin m → Fin 2, ∑ σ : Equiv.Perm (Fin m), ∑ v' : Fin m → Fin 2,
            (∏ i : Fin m, A (u' i) (u i)) * (∏ j : Fin m, (c • A) (v' j) (v j)) *
              (∏ i : Fin m, alt2FormC (u' (σ i)) (v' i)))
          · refine Finset.sum_congr rfl fun u' _ => Finset.sum_comm
          · exact Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin m),
          A.det ^ m * c ^ m * (∏ i : Fin m, alt2FormC (u (σ i)) (v i)) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          -- Reindex `u'` via `u'' i = u' (σ i)` and reindex the `A`-product along `σ`.
          have hReidx :
              (∑ u' : Fin m → Fin 2, ∑ v' : Fin m → Fin 2,
                (∏ i : Fin m, A (u' i) (u i)) * (∏ j : Fin m, (c • A) (v' j) (v j)) *
                  (∏ i : Fin m, alt2FormC (u' (σ i)) (v' i))) =
              ∑ u'' : Fin m → Fin 2, ∑ v' : Fin m → Fin 2,
                ∏ i : Fin m, (c * (A (u'' i) (u (σ i)) * A (v' i) (v i) *
                  alt2FormC (u'' i) (v' i))) := by
            let e : (Fin m → Fin 2) ≃ (Fin m → Fin 2) :=
              Equiv.arrowCongr σ (Equiv.refl (Fin 2))
            refine Fintype.sum_equiv e.symm _ _ fun u' => ?_
            refine Finset.sum_congr rfl fun v' _ => ?_
            have hProdA : (∏ i : Fin m, A (u' i) (u i)) =
                ∏ i : Fin m, A (u' (σ i)) (u (σ i)) :=
              (Equiv.prod_comp σ fun i => A (u' i) (u i)).symm
            rw [hProdA, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            have heSymm : e.symm u' i = u' (σ i) := rfl
            simp only [heSymm, Matrix.smul_apply, smul_eq_mul]
            ring
          rw [hReidx]
          -- Collapse `∑ u'', ∑ v', ∏ i` into `∏ i, ∑ a, ∑ b`.
          have hProdSum :
              (∑ u'' : Fin m → Fin 2, ∑ v' : Fin m → Fin 2,
                ∏ i : Fin m, (c * (A (u'' i) (u (σ i)) * A (v' i) (v i) *
                  alt2FormC (u'' i) (v' i)))) =
              ∏ i : Fin m, (c * ∑ a : Fin 2, ∑ b : Fin 2,
                A a (u (σ i)) * A b (v i) * alt2FormC a b) := by
            let F : Fin m → Fin 2 → Fin 2 → ℂ :=
              fun i a b => c * (A a (u (σ i)) * A b (v i) * alt2FormC a b)
            have h1 : ∀ u'' : Fin m → Fin 2,
                (∑ v' : Fin m → Fin 2, ∏ i : Fin m, F i (u'' i) (v' i)) =
                ∏ i : Fin m, ∑ b : Fin 2, F i (u'' i) b :=
              fun u'' => (Fintype.prod_sum (fun i b => F i (u'' i) b)).symm
            have h2 :
                (∑ u'' : Fin m → Fin 2, ∏ i : Fin m, ∑ b : Fin 2, F i (u'' i) b) =
                ∏ i : Fin m, ∑ a : Fin 2, ∑ b : Fin 2, F i a b :=
              (Fintype.prod_sum (fun i a => ∑ b : Fin 2, F i a b)).symm
            calc
              (∑ u'' : Fin m → Fin 2, ∑ v' : Fin m → Fin 2, ∏ i : Fin m, F i (u'' i) (v' i))
                  = ∑ u'' : Fin m → Fin 2, ∏ i : Fin m, ∑ b : Fin 2, F i (u'' i) b :=
                    Finset.sum_congr rfl fun u'' _ => h1 u''
              _ = ∏ i : Fin m, ∑ a : Fin 2, ∑ b : Fin 2, F i a b := h2
              _ = ∏ i : Fin m, (c * ∑ a : Fin 2, ∑ b : Fin 2,
                    A a (u (σ i)) * A b (v i) * alt2FormC a b) := by
                  refine Finset.prod_congr rfl fun i _ => ?_
                  simp only [F]
                  simp_rw [← Finset.mul_sum]
          rw [hProdSum]
          simp_rw [sum_alt2FormC_mul]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring

private lemma tateTwistedPairAct_symAltPair (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (hDet : A.det ≠ 0) :
    tateTwistedPairAct m A c (symAltPair m) = (c ^ m) • symAltPair m := by
  unfold tateTwistedPairAct
  rw [tensorPairAct_symAltPair, smul_smul]
  congr 1
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hDet, one_pow, one_mul]

private lemma pairingLineGeomInv_eq_twistHom (P : PairRepresentationData)
    {Γ : Type*} [Group Γ] (q : Γ →* P.GalP') (hqSurj : Function.Surjective q)
    (R₁ : Γ →* Matrix (Fin 2) (Fin 2) ℂ) (hDetNe : ∀ γ : Γ, (R₁ γ).det ≠ 0) :
    PairingLineGeomInvSubspace P q R₁ = P.twistHomSubspace := by
  ext v
  change (∀ γ : Γ,
    (tateTwistedPairAct P.scope.m (R₁ γ) ((P.δ (q γ) : ℤ) : ℂ) (symAltPair P.scope.m)
        (fun _ => 0) (fun _ => 1) / (Nat.factorial P.scope.m : ℂ)) • P.τ (q γ) v = v) ↔
    (∀ g : P.GalP', P.τ g v = (((P.δ g : ℤ) ^ P.scope.m : ℤ) : ℂ) • v)
  have hFactNe : (Nat.factorial P.scope.m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero P.scope.m)
  have hScalar : ∀ γ : Γ,
      tateTwistedPairAct P.scope.m (R₁ γ) ((P.δ (q γ) : ℤ) : ℂ) (symAltPair P.scope.m)
        (fun _ => 0) (fun _ => 1) / (Nat.factorial P.scope.m : ℂ) =
      (((P.δ (q γ) : ℤ) ^ P.scope.m : ℤ) : ℂ) := by
    intro γ
    rw [tateTwistedPairAct_symAltPair P.scope.m (R₁ γ) ((P.δ (q γ) : ℤ) : ℂ) (hDetNe γ)]
    simp only [Pi.smul_apply, smul_eq_mul, symAltPair_eval_zero_one]
    rw [mul_div_cancel_right₀ _ hFactNe]
    push_cast
    rfl
  have hSignSq : ∀ g : P.GalP', ((((P.δ g : ℤ) ^ P.scope.m : ℤ) : ℂ)) *
      ((((P.δ g : ℤ) ^ P.scope.m : ℤ) : ℂ)) = 1 := by
    intro g
    rcases Int.units_eq_one_or (P.δ g) with h | h <;> rw [h]
    · simp
    · push_cast
      rw [← mul_pow]
      norm_num
  constructor
  · intro h g
    obtain ⟨γ, rfl⟩ := hqSurj g
    have hγ := h γ
    rw [hScalar γ] at hγ
    calc
      P.τ (q γ) v = (1 : ℂ) • P.τ (q γ) v := (one_smul ℂ _).symm
      _ = ((((P.δ (q γ) : ℤ) ^ P.scope.m : ℤ) : ℂ) *
            (((P.δ (q γ) : ℤ) ^ P.scope.m : ℤ) : ℂ)) • P.τ (q γ) v := by
            rw [hSignSq (q γ)]
      _ = (((P.δ (q γ) : ℤ) ^ P.scope.m : ℤ) : ℂ) •
            ((((P.δ (q γ) : ℤ) ^ P.scope.m : ℤ) : ℂ) • P.τ (q γ) v) := mul_smul _ _ _
      _ = (((P.δ (q γ) : ℤ) ^ P.scope.m : ℤ) : ℂ) • v := by rw [hγ]
  · intro h γ
    rw [hScalar γ, h (q γ), smul_smul, hSignSq (q γ), one_smul]

/-! ### Part 2: Theorem 4.1 Local Brauer Euler-Factor & Global Epsilon Induction -/

private lemma brauerCosetCharSum_eq_group_avg {R : PairRepresentationData}
    {A : SimultaneousAutomorphyContext} (B : BrauerProductData R A)
    (b : Fin B.numFactors) (g : B.GalH') :
    brauerCosetCharSum B b g =
      ((Fintype.card (B.subJ b) : ℂ)⁻¹) *
        ∑ x : B.GalH',
          if h : x⁻¹ * g * x ∈ B.subJ b then (B.charJ b ⟨x⁻¹ * g * x, h⟩ : ℂ) else 0 := by
  let _ : Fintype (B.GalH' ⧸ B.subJ b) := Fintype.ofFinite _
  unfold brauerCosetCharSum
  -- Bijection `(GalH' ⧸ subJ b) × subJ b ≃ GalH'` via `(y, s) ↦ Quotient.out y * s.1`.
  let e : (B.GalH' ⧸ B.subJ b) × B.subJ b ≃ B.GalH' :=
    { toFun := fun p => Quotient.out p.1 * p.2.1
      invFun := fun x =>
        (QuotientGroup.mk x,
          ⟨(Quotient.out (QuotientGroup.mk x : B.GalH' ⧸ B.subJ b))⁻¹ * x, by
            have hMk : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk x : B.GalH' ⧸ B.subJ b)) :
                B.GalH' ⧸ B.subJ b) = QuotientGroup.mk x := Quotient.out_eq _
            exact QuotientGroup.eq.mp hMk⟩)
      left_inv := fun ⟨y, s⟩ => by
        have hMk : (QuotientGroup.mk (Quotient.out y * s.1) : B.GalH' ⧸ B.subJ b) = y := by
          have h1 : (QuotientGroup.mk (Quotient.out y * s.1) : B.GalH' ⧸ B.subJ b) =
              QuotientGroup.mk (Quotient.out y) :=
            QuotientGroup.eq.mpr (by simp [mul_assoc, (B.subJ b).inv_mem s.2])
          exact h1.trans (Quotient.out_eq y)
        apply Prod.ext
        · exact hMk
        · apply Subtype.ext
          change (Quotient.out (QuotientGroup.mk (Quotient.out y * s.1) : B.GalH' ⧸ B.subJ b))⁻¹ *
              (Quotient.out y * s.1) = s.1
          rw [hMk, ← mul_assoc, inv_mul_cancel, one_mul]
      right_inv := fun x => by
        dsimp only
        rw [mul_inv_cancel_left] }
  have hSumEq :
      (∑ x : B.GalH',
        if h : x⁻¹ * g * x ∈ B.subJ b then (B.charJ b ⟨x⁻¹ * g * x, h⟩ : ℂ) else 0) =
      ∑ y : B.GalH' ⧸ B.subJ b, ∑ s : B.subJ b,
        if h : (Quotient.out y * s.1)⁻¹ * g * (Quotient.out y * s.1) ∈ B.subJ b then
          (B.charJ b ⟨(Quotient.out y * s.1)⁻¹ * g * (Quotient.out y * s.1), h⟩ : ℂ)
        else 0 := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  rw [hSumEq]
  have hInner : ∀ y : B.GalH' ⧸ B.subJ b,
      (∑ s : B.subJ b,
        if h : (Quotient.out y * s.1)⁻¹ * g * (Quotient.out y * s.1) ∈ B.subJ b then
          (B.charJ b ⟨(Quotient.out y * s.1)⁻¹ * g * (Quotient.out y * s.1), h⟩ : ℂ)
        else 0) =
      (Fintype.card (B.subJ b) : ℂ) *
        (if h : (Quotient.out y)⁻¹ * g * Quotient.out y ∈ B.subJ b then
          (B.charJ b ⟨(Quotient.out y)⁻¹ * g * Quotient.out y, h⟩ : ℂ)
        else 0) := by
    intro y
    have hTerm : ∀ s : B.subJ b,
        (if h : (Quotient.out y * s.1)⁻¹ * g * (Quotient.out y * s.1) ∈ B.subJ b then
          (B.charJ b ⟨(Quotient.out y * s.1)⁻¹ * g * (Quotient.out y * s.1), h⟩ : ℂ)
        else 0) =
        (if h : (Quotient.out y)⁻¹ * g * Quotient.out y ∈ B.subJ b then
          (B.charJ b ⟨(Quotient.out y)⁻¹ * g * Quotient.out y, h⟩ : ℂ)
        else 0) := by
      intro s
      have hConjEq : (Quotient.out y * s.1)⁻¹ * g * (Quotient.out y * s.1) =
          s.1⁻¹ * ((Quotient.out y)⁻¹ * g * Quotient.out y) * s.1 := by
        simp [mul_inv_rev, mul_assoc]
      have hMemIff : (Quotient.out y * s.1)⁻¹ * g * (Quotient.out y * s.1) ∈ B.subJ b ↔
          (Quotient.out y)⁻¹ * g * Quotient.out y ∈ B.subJ b := by
        rw [hConjEq]
        constructor
        · intro h
          have h1 := (B.subJ b).mul_mem ((B.subJ b).mul_mem s.2 h) ((B.subJ b).inv_mem s.2)
          simpa [mul_assoc] using h1
        · intro h
          exact (B.subJ b).mul_mem ((B.subJ b).mul_mem ((B.subJ b).inv_mem s.2) h) s.2
      by_cases hy : (Quotient.out y)⁻¹ * g * Quotient.out y ∈ B.subJ b
      · have hys : (Quotient.out y * s.1)⁻¹ * g * (Quotient.out y * s.1) ∈ B.subJ b :=
          hMemIff.mpr hy
        rw [dite_eq_left hys, dite_eq_left hy]
        have hSub : (⟨(Quotient.out y * s.1)⁻¹ * g * (Quotient.out y * s.1), hys⟩ : B.subJ b) =
            s⁻¹ * ⟨(Quotient.out y)⁻¹ * g * Quotient.out y, hy⟩ * s :=
          Subtype.ext hConjEq
        rw [hSub, map_mul, map_mul, map_inv, mul_comm (B.charJ b s)⁻¹, mul_assoc,
          inv_mul_cancel, mul_one]
      · have hys : (Quotient.out y * s.1)⁻¹ * g * (Quotient.out y * s.1) ∉ B.subJ b :=
          fun h => hy (hMemIff.mp h)
        rw [dite_eq_right hys, dite_eq_right hy]
    simp_rw [hTerm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hInner, ← Finset.mul_sum]
  have hCardNe : (Fintype.card (B.subJ b) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hCardNe, one_mul]

private lemma brauer_local_euler_product_from_hasSum {R : PairRepresentationData}
    {A : SimultaneousAutomorphyContext} (B : BrauerProductData R A)
    (g_v : B.GalH') (a_v : ℕ → ℂ) (q_pow : ℕ → ℂ → ℂ)
    (localLog : Fin B.numFactors → ℂ → ℂ) (targetLog : ℂ → ℂ)
    (localFactor : Fin B.numFactors → ℂ → ℂ) (targetLocalFactor : ℂ → ℂ)
    (hLocalFactorExp : ∀ b, ∀ u ∈ HalfPlaneGt 1, localFactor b u = Complex.exp (localLog b u))
    (hTargetFactorExp : ∀ u ∈ HalfPlaneGt 1, targetLocalFactor u = Complex.exp (targetLog u))
    (hLocalLogHasSum : ∀ b, ∀ u ∈ HalfPlaneGt 1,
      HasSum (fun m : ℕ =>
        (a_v (m + 1) * brauerCosetCharSum B b (g_v ^ (m + 1))) * q_pow (m + 1) u) (localLog b u))
    (hTargetLogHasSum : ∀ u ∈ HalfPlaneGt 1,
      HasSum (fun m : ℕ =>
        (a_v (m + 1) * LinearMap.trace ℂ R.V_tau (R.τ_P (B.resH' (g_v ^ (m + 1))))) *
          q_pow (m + 1) u)
        (targetLog u)) :
    ∀ u ∈ HalfPlaneGt 1,
      (∏ b : Fin B.numFactors, (localFactor b u) ^ (B.d b)) = targetLocalFactor u := by
  intro u hu
  have hSumHasSum :
      HasSum (fun m : ℕ =>
        ∑ b : Fin B.numFactors,
          (B.d b : ℂ) * ((a_v (m + 1) * brauerCosetCharSum B b (g_v ^ (m + 1))) * q_pow (m + 1) u))
        (∑ b : Fin B.numFactors, (B.d b : ℂ) * localLog b u) :=
    hasSum_sum fun b _ => (hLocalLogHasSum b u hu).mul_left (B.d b : ℂ)
  have hTermEq : ∀ m : ℕ,
      (∑ b : Fin B.numFactors,
        (B.d b : ℂ) * ((a_v (m + 1) * brauerCosetCharSum B b (g_v ^ (m + 1))) * q_pow (m + 1) u)) =
      (a_v (m + 1) * LinearMap.trace ℂ R.V_tau (R.τ_P (B.resH' (g_v ^ (m + 1))))) *
        q_pow (m + 1) u := by
    intro m
    have hChar := B.hBrauerChar (g_v ^ (m + 1))
    simp_rw [← brauerCosetCharSum_eq_group_avg B _ (g_v ^ (m + 1))] at hChar
    rw [hChar, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hLogEq : (∑ b : Fin B.numFactors, (B.d b : ℂ) * localLog b u) = targetLog u := by
    have hSumHasSum' : HasSum (fun m : ℕ =>
        (a_v (m + 1) * LinearMap.trace ℂ R.V_tau (R.τ_P (B.resH' (g_v ^ (m + 1))))) *
          q_pow (m + 1) u)
        (∑ b : Fin B.numFactors, (B.d b : ℂ) * localLog b u) := by
      simpa only [hTermEq] using hSumHasSum
    exact hSumHasSum'.unique (hTargetLogHasSum u hu)
  calc
    (∏ b : Fin B.numFactors, (localFactor b u) ^ (B.d b))
        = ∏ b : Fin B.numFactors, (Complex.exp (localLog b u)) ^ (B.d b) :=
          Finset.prod_congr rfl fun b _ => by rw [hLocalFactorExp b u hu]
    _ = ∏ b : Fin B.numFactors, Complex.exp ((B.d b : ℂ) * localLog b u) :=
          Finset.prod_congr rfl fun b _ => by rw [← Complex.exp_int_mul]
    _ = Complex.exp (∑ b : Fin B.numFactors, (B.d b : ℂ) * localLog b u) :=
          (Complex.exp_sum _ _).symm
    _ = Complex.exp (targetLog u) := by rw [hLogEq]
    _ = targetLocalFactor u := (hTargetFactorExp u hu).symm

/-- **Bridge A3 (Remark 4.2 Determinant/Tate-Twist Cancellation & Theorem 4.1 Local Brauer
Euler-Factor / Global Epsilon-Induction Bridge):**
1. `symAltPair m` is symmetric in both slots (`Sym^m(ℂ²) ⊗ Sym^m(ℂ²)`) and nonzero
   (`symAltPair m (fun _ => 0) (fun _ => 1) = (m! : ℂ) ≠ 0`).
2. `tensorPairAct m A (c • A) (symAltPair m) = (A.det ^ m * c ^ m) • symAltPair m`, and when
   `A.det ≠ 0`, `tateTwistedPairAct m A c (symAltPair m) = (c ^ m) • symAltPair m`.
3. `PairingLineGeomInvSubspace P q R₁ = P.twistHomSubspace` (comparing `Γ`-invariance along
   surjection `q : Γ →* P.GalP'` with `P.twistHomSubspace`, giving equal `finrank = P.twistHomDim`).
4. From `B.hBrauerChar`, proves the coset-sum character identity, the exact signed local and
   finite-set Euler-factor products on `Re u > 1` (original & dual), shifted global matches from
   supplied convergence along `exhaust`, and the global epsilon equality
   `∏_{v ∈ S_places} eps_target_loc v u = B.ε u` from the supplied product-1 law
   `hGlobalConstProd`, `hLocalEpsInd`, and `hFactorEpsProd`. -/
theorem theorem_4_1_pairing_line_and_brauer_local_bridge_proof
    {R : PairRepresentationData} {A : SimultaneousAutomorphyContext}
    (B : BrauerProductData R A)
    {Γ : Type*} [Group Γ] (q : Γ →* R.GalP') (hqSurj : Function.Surjective q)
    (R₁ : Γ →* Matrix (Fin 2) (Fin 2) ℂ) (hDetNe : ∀ γ : Γ, (R₁ γ).det ≠ 0)
    (L : BrauerLocalEulerEpsilonContext B) :
    (∀ (τ₁ τ₂ : Equiv.Perm (Fin R.scope.m)) (u v : Fin R.scope.m → Fin 2),
      symAltPair R.scope.m (u ∘ τ₁) (v ∘ τ₂) = symAltPair R.scope.m u v) ∧
    symAltPair R.scope.m (fun _ => 0) (fun _ => 1) = (Nat.factorial R.scope.m : ℂ) ∧
    (∀ (γ : Γ),
      tensorPairAct R.scope.m (R₁ γ) (((R.δ (q γ) : ℤ) : ℂ) • R₁ γ) (symAltPair R.scope.m) =
        ((R₁ γ).det ^ R.scope.m * ((R.δ (q γ) : ℤ) : ℂ) ^ R.scope.m) • symAltPair R.scope.m) ∧
    (∀ (γ : Γ),
      tateTwistedPairAct R.scope.m (R₁ γ) ((R.δ (q γ) : ℤ) : ℂ) (symAltPair R.scope.m) =
        (((R.δ (q γ) : ℤ) : ℂ) ^ R.scope.m) • symAltPair R.scope.m) ∧
    PairingLineGeomInvSubspace R q R₁ = R.twistHomSubspace ∧
    Module.finrank ℂ (PairingLineGeomInvSubspace R q R₁) = R.twistHomDim ∧
    (∀ (b : Fin B.numFactors) (g : B.GalH'),
      brauerCosetCharSum B b g =
        ((Fintype.card (B.subJ b) : ℂ)⁻¹) *
          ∑ x : B.GalH',
            if h : x⁻¹ * g * x ∈ B.subJ b then (B.charJ b ⟨x⁻¹ * g * x, h⟩ : ℂ) else 0) ∧
    (∀ (v : L.UnramPlace), ∀ u ∈ HalfPlaneGt 1,
      (∏ b : Fin B.numFactors, (L.localFactor b v u) ^ (B.d b)) = L.targetLocalFactor v u) ∧
    (∀ (T : Finset L.UnramPlace), ∀ u ∈ HalfPlaneGt 1,
      (∏ b : Fin B.numFactors, (∏ v ∈ T, L.localFactor b v u) ^ (B.d b)) =
        ∏ v ∈ T, L.targetLocalFactor v u) ∧
    (∀ (v : L.UnramPlace), ∀ u ∈ HalfPlaneGt 1,
      (∏ b : Fin B.numFactors, (L.localFactorDual b v u) ^ (B.d b)) =
        L.targetLocalFactorDual v u) ∧
    (∀ (T : Finset L.UnramPlace), ∀ u ∈ HalfPlaneGt 1,
      (∏ b : Fin B.numFactors, (∏ v ∈ T, L.localFactorDual b v u) ^ (B.d b)) =
        ∏ v ∈ T, L.targetLocalFactorDual v u) ∧
    (∀ u ∈ HalfPlaneGt 1, B.Λ u = L.q_loc u * L.L_incomplete_shifted u) ∧
    (∀ u ∈ HalfPlaneGt 1, B.Λ_dual u = L.q_loc_dual u * L.L_incomplete_dual_shifted u) ∧
    (∀ u : ℂ, (∏ v ∈ L.S_places, L.eps_target_loc v u) = B.ε u) := by
  have hSubEq := pairingLineGeomInv_eq_twistHom R q hqSurj R₁ hDetNe
  have hLoc : ∀ (v : L.UnramPlace), ∀ u ∈ HalfPlaneGt 1,
      (∏ b : Fin B.numFactors, (L.localFactor b v u) ^ (B.d b)) = L.targetLocalFactor v u :=
    fun v => brauer_local_euler_product_from_hasSum B (L.g_v v) (L.a_v v) (L.q_pow v)
      (fun b => L.localLog b v) (L.targetLog v)
      (fun b => L.localFactor b v) (L.targetLocalFactor v)
      (fun b => L.hLocalFactorExp b v) (L.hTargetFactorExp v)
      (fun b => L.hLocalLogHasSum b v) (L.hTargetLogHasSum v)
  have hLocDual : ∀ (v : L.UnramPlace), ∀ u ∈ HalfPlaneGt 1,
      (∏ b : Fin B.numFactors, (L.localFactorDual b v u) ^ (B.d b)) =
        L.targetLocalFactorDual v u :=
    fun v => brauer_local_euler_product_from_hasSum B (L.g_v v)⁻¹ (L.a_v_dual v) (L.q_pow v)
      (fun b => L.localLogDual b v) (L.targetLogDual v)
      (fun b => L.localFactorDual b v) (L.targetLocalFactorDual v)
      (fun b => L.hLocalFactorDualExp b v) (L.hTargetFactorDualExp v)
      (fun b => L.hLocalLogDualHasSum b v) (L.hTargetLogDualHasSum v)
  have hTrunc : ∀ (T : Finset L.UnramPlace), ∀ u ∈ HalfPlaneGt 1,
      (∏ b : Fin B.numFactors, (∏ v ∈ T, L.localFactor b v u) ^ (B.d b)) =
        ∏ v ∈ T, L.targetLocalFactor v u := by
    intro T u hu
    calc
      (∏ b : Fin B.numFactors, (∏ v ∈ T, L.localFactor b v u) ^ (B.d b))
          = ∏ b : Fin B.numFactors, ∏ v ∈ T, (L.localFactor b v u) ^ (B.d b) :=
            Finset.prod_congr rfl fun b _ => (Finset.prod_zpow _ _ _).symm
      _ = ∏ v ∈ T, ∏ b : Fin B.numFactors, (L.localFactor b v u) ^ (B.d b) :=
            Finset.prod_comm
      _ = ∏ v ∈ T, L.targetLocalFactor v u :=
            Finset.prod_congr rfl fun v _ => hLoc v u hu
  have hTruncDual : ∀ (T : Finset L.UnramPlace), ∀ u ∈ HalfPlaneGt 1,
      (∏ b : Fin B.numFactors, (∏ v ∈ T, L.localFactorDual b v u) ^ (B.d b)) =
        ∏ v ∈ T, L.targetLocalFactorDual v u := by
    intro T u hu
    calc
      (∏ b : Fin B.numFactors, (∏ v ∈ T, L.localFactorDual b v u) ^ (B.d b))
          = ∏ b : Fin B.numFactors, ∏ v ∈ T, (L.localFactorDual b v u) ^ (B.d b) :=
            Finset.prod_congr rfl fun b _ => (Finset.prod_zpow _ _ _).symm
      _ = ∏ v ∈ T, ∏ b : Fin B.numFactors, (L.localFactorDual b v u) ^ (B.d b) :=
            Finset.prod_comm
      _ = ∏ v ∈ T, L.targetLocalFactorDual v u :=
            Finset.prod_congr rfl fun v _ => hLocDual v u hu
  have hGlobalEuler : ∀ u ∈ HalfPlaneGt 1, B.Λ u = L.q_loc u * L.L_incomplete_shifted u := by
    intro u hu
    have hLimLHS : Filter.Tendsto
        (fun N : ℕ => ∏ b : Fin B.numFactors, (∏ v ∈ L.exhaust N, L.localFactor b v u) ^ (B.d b))
        Filter.atTop (nhds (∏ b : Fin B.numFactors, (L.unramProd b u) ^ (B.d b))) :=
      tendsto_finsetProd Finset.univ fun b _ =>
        (L.hLocalProdTendsto b u hu).zpow₀ (B.d b) (Or.inl (L.hUnramProdNe b u hu))
    have hLimRHS : Filter.Tendsto
        (fun N : ℕ => ∏ b : Fin B.numFactors, (∏ v ∈ L.exhaust N, L.localFactor b v u) ^ (B.d b))
        Filter.atTop (nhds (L.L_incomplete_shifted u)) := by
      simpa only [fun N => hTrunc (L.exhaust N) u hu] using L.hTargetProdTendsto u hu
    have hUnramEq : (∏ b : Fin B.numFactors, (L.unramProd b u) ^ (B.d b)) =
        L.L_incomplete_shifted u :=
      tendsto_nhds_unique hLimLHS hLimRHS
    calc
      B.Λ u = ∏ b : Fin B.numFactors, (L.badArchFactor b u * L.unramProd b u) ^ (B.d b) :=
            Finset.prod_congr rfl fun b _ => by rw [L.hFactorSplit b u hu]
      _ = ∏ b : Fin B.numFactors, ((L.badArchFactor b u) ^ (B.d b) * (L.unramProd b u) ^ (B.d b)) :=
            Finset.prod_congr rfl fun b _ => mul_zpow _ _ _
      _ = (∏ b : Fin B.numFactors, (L.badArchFactor b u) ^ (B.d b)) *
            (∏ b : Fin B.numFactors, (L.unramProd b u) ^ (B.d b)) :=
            Finset.prod_mul_distrib
      _ = L.q_loc u * L.L_incomplete_shifted u := by rw [hUnramEq]; rfl
  have hGlobalEulerDual : ∀ u ∈ HalfPlaneGt 1,
      B.Λ_dual u = L.q_loc_dual u * L.L_incomplete_dual_shifted u := by
    intro u hu
    have hLimLHS : Filter.Tendsto
        (fun N : ℕ => ∏ b : Fin B.numFactors, (∏ v ∈ L.exhaust N, L.localFactorDual b v u) ^ (B.d b))
        Filter.atTop (nhds (∏ b : Fin B.numFactors, (L.unramProdDual b u) ^ (B.d b))) :=
      tendsto_finsetProd Finset.univ fun b _ =>
        (L.hLocalProdDualTendsto b u hu).zpow₀ (B.d b) (Or.inl (L.hUnramProdDualNe b u hu))
    have hLimRHS : Filter.Tendsto
        (fun N : ℕ => ∏ b : Fin B.numFactors, (∏ v ∈ L.exhaust N, L.localFactorDual b v u) ^ (B.d b))
        Filter.atTop (nhds (L.L_incomplete_dual_shifted u)) := by
      simpa only [fun N => hTruncDual (L.exhaust N) u hu] using L.hTargetProdDualTendsto u hu
    have hUnramEq : (∏ b : Fin B.numFactors, (L.unramProdDual b u) ^ (B.d b)) =
        L.L_incomplete_dual_shifted u :=
      tendsto_nhds_unique hLimLHS hLimRHS
    calc
      B.Λ_dual u = ∏ b : Fin B.numFactors, (L.badArchFactorDual b u * L.unramProdDual b u) ^ (B.d b) :=
            Finset.prod_congr rfl fun b _ => by rw [L.hFactorDualSplit b u hu]
      _ = ∏ b : Fin B.numFactors,
            ((L.badArchFactorDual b u) ^ (B.d b) * (L.unramProdDual b u) ^ (B.d b)) :=
            Finset.prod_congr rfl fun b _ => mul_zpow _ _ _
      _ = (∏ b : Fin B.numFactors, (L.badArchFactorDual b u) ^ (B.d b)) *
            (∏ b : Fin B.numFactors, (L.unramProdDual b u) ^ (B.d b)) :=
            Finset.prod_mul_distrib
      _ = L.q_loc_dual u * L.L_incomplete_dual_shifted u := by rw [hUnramEq]; rfl
  refine ⟨fun τ₁ τ₂ u v =>
      (symAltPair_symm_left R.scope.m τ₁ u (v ∘ τ₂)).trans (symAltPair_symm_right R.scope.m τ₂ u v),
    symAltPair_eval_zero_one R.scope.m,
    fun γ => tensorPairAct_symAltPair R.scope.m (R₁ γ) ((R.δ (q γ) : ℤ) : ℂ),
    fun γ => tateTwistedPairAct_symAltPair R.scope.m (R₁ γ) ((R.δ (q γ) : ℤ) : ℂ) (hDetNe γ),
    hSubEq,
    by rw [hSubEq]; rfl,
    brauerCosetCharSum_eq_group_avg B,
    hLoc,
    hTrunc,
    hLocDual,
    hTruncDual,
    hGlobalEuler,
    hGlobalEulerDual,
    fun u => ?_⟩
  calc
    (∏ v ∈ L.S_places, L.eps_target_loc v u)
        = ∏ v ∈ L.S_places, (L.c_loc v * ∏ b : Fin B.numFactors, (L.eps_factor_loc b v u) ^ (B.d b)) :=
          Finset.prod_congr rfl fun v hv => L.hLocalEpsInd v hv u
    _ = (∏ v ∈ L.S_places, L.c_loc v) *
          ∏ v ∈ L.S_places, ∏ b : Fin B.numFactors, (L.eps_factor_loc b v u) ^ (B.d b) :=
          Finset.prod_mul_distrib
    _ = ∏ b : Fin B.numFactors, ∏ v ∈ L.S_places, (L.eps_factor_loc b v u) ^ (B.d b) := by
          rw [L.hGlobalConstProd, one_mul, Finset.prod_comm]
    _ = ∏ b : Fin B.numFactors, (∏ v ∈ L.S_places, L.eps_factor_loc b v u) ^ (B.d b) :=
          Finset.prod_congr rfl fun b _ => Finset.prod_zpow _ _ _
    _ = ∏ b : Fin B.numFactors, (B.factorEps b u) ^ (B.d b) :=
          Finset.prod_congr rfl fun b _ => by rw [L.hFactorEpsProd b u]
    _ = B.ε u := rfl

end RMSatoTate.Proofs
