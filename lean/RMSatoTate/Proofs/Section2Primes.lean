-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import RMSatoTate.Defs.Analytic
public import RMSatoTate.Defs.Applications
public import RMSatoTate.Defs.Core

/-!
# Proofs for Section 2.2 (Theorem 2.2 and Corollary 2.3)

Proves:
- Submodular interval splitting, oscillating profile mixture, unitary quadratic correlation,
  and canonical shared-trace prime estimates & Dirichlet convergence (`Theorem 2.2`).
- Arbitrary-group Frobenius reciprocity, induced orbit trace splitting, exact residue-degree
  orbit reindexing (`placeFejerRamp ∅`, `placePowSum ∅`, `placeLogEulerPartial ∅`), and
  full stability under arbitrary finite place deletions `S' : Finset F.Place` (`Corollary 2.3`).
-/

public section

open scoped BigOperators Matrix
open Filter MeasureTheory
open RMSatoTate.Defs

namespace RMSatoTate.Proofs

/-! ### Submodular interval splitting (Theorem 2.2, Eq. (2.4)) -/

private theorem submodular_split_list_exact
    {α : Type*} [DistribLattice α] [OrderBot α]
    (S : SubmodularCost α) (P : α) (Js : List α)
    (hDisj : Js.Pairwise (fun a b => a ⊓ b = ⊥)) :
    (Js.map (fun J => S.cost (P ⊓ J))).sum + S.cost (Js.foldl (· ⊔ ·) P) ≤
      S.cost P + (Js.map S.cost).sum := by
  induction Js generalizing P with
  | nil => simp
  | cons J rest ih =>
    rcases List.pairwise_cons.mp hDisj with ⟨hJrest, hrest⟩
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    have h1 := S.hSubmod P J
    have h2 := ih (P ⊔ J) hrest
    have hmap : rest.map (fun K => S.cost ((P ⊔ J) ⊓ K)) = rest.map (fun K => S.cost (P ⊓ K)) := by
      refine List.map_congr_left fun K hK => ?_
      rw [inf_sup_right, hJrest K hK, sup_bot_eq]
    rw [hmap] at h2
    linarith

theorem theorem_2_2_submodular_split
    {α : Type*} [DistribLattice α] [OrderBot α]
    (S : SubmodularCost α) (P : α) (n : ℕ) (J : Fin n → α)
    (hDisj : Pairwise (fun i j => J i ⊓ J j = ⊥)) :
    (∑ k : Fin n, S.cost (P ⊓ J k)) ≤ S.cost P + ∑ k : Fin n, S.cost (J k) := by
  have hlistDisj : (List.ofFn J).Pairwise (fun a b => a ⊓ b = ⊥) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    exact hDisj (Fin.ne_of_lt hij)
  have hex := submodular_split_list_exact S P (List.ofFn J) hlistDisj
  have hnn := S.hNonneg ((List.ofFn J).foldl (· ⊔ ·) P)
  have hsumL : ((List.ofFn J).map (fun K => S.cost (P ⊓ K))).sum =
      ∑ k : Fin n, S.cost (P ⊓ J k) := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  have hsumR : ((List.ofFn J).map S.cost).sum = ∑ k : Fin n, S.cost (J k) := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hsumL, hsumR] at hex
  linarith

/-! ### Oscillating profile mixture bounds (Theorem 2.2) -/

theorem theorem_2_2_oscillating_mixture (O : OscillatingIntervalData) (v₁ v₂ : ℝ) :
    (|O.d₁ O.a| / 4 + |O.d₂ O.a| / 4 +
      (∫ y in O.a..O.c, |O.d₁' y|) / 4 + (∫ y in O.a..O.c, |O.d₂' y|) / 4) ≤ 1 ∧
    ∀ t ∈ Set.Icc O.a O.c,
      ((O.d₁ O.a + ∫ y in O.a..t, O.d₁' y) * v₁ +
       (O.d₂ O.a + ∫ y in O.a..t, O.d₂' y) * v₂) / 4 =
      (O.d₁ t * v₁ + O.d₂ t * v₂) / 4 := by
  refine ⟨?_, fun t ht => ?_⟩
  · linarith [O.hInit₁, O.hInit₂, O.hVar₁, O.hVar₂]
  · rw [← O.hFTC₁ t ht, ← O.hFTC₂ t ht]

/-! ### Unitary quadratic correlation and time-overlap ramp (Theorem 2.2) -/

theorem theorem_2_2_unitary_correlation
    {H : Type*} [Group H] {d : ℕ} (U : UnitaryMatrixRep H d) (g h : H)
    (X l : ℝ) (_hlX : l ≤ X) :
    (∑ r : Fin d, ∑ s : Fin d, (star (U.ρ g r s) * U.ρ (g * h) r s).re) =
      (Matrix.trace (U.ρ h)).re ∧
    (∫ t in (0 : ℝ)..(X - l),
      Real.exp (-t / 2) * Real.exp (-(t + l) / 2) * Real.exp t) =
      (X - l) * Real.exp (-l / 2) := by
  refine ⟨?_, ?_⟩
  · have hUleft : (U.ρ g)ᴴ * U.ρ g = 1 :=
      mul_eq_one_comm.mp (U.hUnitary g)
    have hre : (∑ r : Fin d, ∑ s : Fin d, (star (U.ρ g r s) * U.ρ (g * h) r s).re) =
        (∑ r : Fin d, ∑ s : Fin d, star (U.ρ g r s) * U.ρ (g * h) r s).re := by
      simp [Complex.re_sum]
    rw [hre]
    congr 1
    have htr : (∑ r : Fin d, ∑ s : Fin d, star (U.ρ g r s) * U.ρ (g * h) r s) =
        ((U.ρ g)ᴴ * U.ρ (g * h)).trace := by
      rw [Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [htr, map_mul, ← Matrix.mul_assoc, hUleft, Matrix.one_mul]
  · have hint : (fun t : ℝ => Real.exp (-t / 2) * Real.exp (-(t + l) / 2) * Real.exp t) =
        fun _ : ℝ => Real.exp (-l / 2) := by
      funext t
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hint, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-! ### Canonical shared-trace prime estimates (Theorem 2.2) -/

private lemma sqrt_isBigO_sqrt_log_sq :
    (fun x : ℝ => Real.sqrt x) =O[atTop]
      (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have h2x : Real.exp 1 ≤ 2 * x := by
    have : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    linarith
  have hlog : 1 ≤ Real.log (2 * x) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * x) := Real.log_le_log (Real.exp_pos 1) h2x
  have hsq : 1 ≤ (Real.log (2 * x)) ^ 2 := by nlinarith
  have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  rw [one_mul, Real.norm_of_nonneg hsqrt, Real.norm_of_nonneg (by positivity)]
  nlinarith

private lemma one_isBigO_sqrt_log :
    (fun _ : ℝ => (1 : ℝ)) =O[atTop]
      (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx1 : (1 : ℝ) ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hsqrt1 : 1 ≤ Real.sqrt x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx1
  have h2x : Real.exp 1 ≤ 2 * x := by
    have : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    linarith
  have hlog1 : 1 ≤ Real.log (2 * x) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * x) := Real.log_le_log (Real.exp_pos 1) h2x
  rw [one_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1),
    Real.norm_of_nonneg (by positivity)]
  nlinarith

private lemma log_sq_isBigO_sqrt_log_sq :
    (fun x : ℝ => (Real.log (2 * x)) ^ 2) =O[atTop]
      (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hsqrt1 : 1 ≤ Real.sqrt x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx
  rw [one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (Real.log (2 * x))]

private lemma log_two_le_log_two_add_abs (α : ℝ) : Real.log 2 ≤ Real.log (2 + |α|) := by
  apply Real.log_le_log (by norm_num : (0 : ℝ) < 2)
  linarith [abs_nonneg α]

private lemma Icc_one_eq_insert_two (M : ℕ) :
    Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- Exact canonical partition `canonicalPrimePowSum = canonicalPrimeLogSum + canonicalHigherPowSum`
for EVERY `x : ℝ`. -/
private lemma canonicalPrimePowSum_eq_add
    (isRet : ℕ → Prop) [DecidablePred isRet] (b : ℕ → ℕ → ℂ) (x : ℝ) :
    canonicalPrimePowSum isRet b x =
      canonicalPrimeLogSum isRet b x + canonicalHigherPowSum isRet b x := by
  simp only [canonicalPrimePowSum, canonicalPrimeLogSum, canonicalHigherPowSum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [retainedPrimesLe, Finset.mem_filter, Finset.mem_range] at hp
  have hp2 : 2 ≤ p := hp.2.1.two_le
  have hpLeFloor : p ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp hp.1
  have hxNonneg : 0 ≤ x := by
    by_contra hx
    have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega
  have hpLeX : (p : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hpLeFloor) (Nat.floor_le hxNonneg)
  rw [Icc_one_eq_insert_two, Finset.sum_insert (by simp)]
  simp only [pow_one, hpLeX, ↓reduceIte]

theorem theorem_2_2_prime_estimates (E : PrimeEstimateContext) :
    (∃ C_U : ℝ, 0 ≤ C_U ∧ ∀ α : ℝ, ∀ X : ℝ, 1 ≤ X →
      (E.fejerRamp α X).re ≤ C_U * X * Real.log (2 + |α|)) ∧
    E.primePowSum =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) ∧
    E.primeSum =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) ∧
    (∀ K : Set ℂ, K ⊆ HalfPlaneGt ((1 : ℝ) / 2) → IsCompact K →
      TendstoUniformlyOn E.logEulerPartial E.logEulerLimit atTop K) ∧
    DifferentiableOn ℂ E.logEulerLimit (HalfPlaneGt ((1 : ℝ) / 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heps2 : 0 < E.eps ^ 2 := sq_pos_of_pos E.hEpsPos
  have hFejer : ∃ C_U : ℝ, 0 ≤ C_U ∧ ∀ α : ℝ, ∀ X : ℝ, 1 ≤ X →
      (E.fejerRamp α X).re ≤ C_U * X * Real.log (2 + |α|) := by
    refine ⟨(E.C_cost + E.C_scalar / Real.log 2) / E.eps ^ 2, ?_, fun α X hX => ?_⟩
    · exact div_nonneg (add_nonneg E.hCostNonneg (div_nonneg E.hScalarNonneg hlog2.le)) heps2.le
    · have harea : E.eps ^ 2 * (E.fejerRamp α X).re ≤
          E.C_cost * X * Real.log (2 + |α|) + E.C_scalar * X := by
        have h1 := E.hAreaIneq α X hX
        have h2 := E.hQuadExpand α X hX
        have h3 := E.hLinZero E.hNoInv α X hX
        have h4 := E.hScalarRect α X hX
        have hsub := theorem_2_2_submodular_split E.submod (E.profileP α X)
          (E.numSlots α X) (E.slotJ α X) (E.hSlotDisj α X)
        have h5 := E.hProfilePlusSlotsCost α X hX
        rw [h3, mul_zero, add_zero] at h2
        have hbEq : E.b = fun p j =>
            ∑ h ∈ E.supp p, (E.prob p h : ℂ) * Matrix.trace (E.U.ρ (h ^ j)) := rfl
        dsimp [PrimeEstimateContext.fejerRamp]
        rw [hbEq]
        linarith
      have hX0 : 0 ≤ X := by linarith
      have hlogα : Real.log 2 ≤ Real.log (2 + |α|) := log_two_le_log_two_add_abs α
      have hsc : E.C_scalar * X ≤ (E.C_scalar / Real.log 2) * X * Real.log (2 + |α|) := by
        have h1 : 1 ≤ Real.log (2 + |α|) / Real.log 2 := (one_le_div hlog2).mpr hlogα
        have h2 : E.C_scalar * X * 1 ≤ E.C_scalar * X * (Real.log (2 + |α|) / Real.log 2) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg E.hScalarNonneg hX0)
        calc E.C_scalar * X = E.C_scalar * X * 1 := (mul_one _).symm
          _ ≤ E.C_scalar * X * (Real.log (2 + |α|) / Real.log 2) := h2
          _ = (E.C_scalar / Real.log 2) * X * Real.log (2 + |α|) := by ring
      have hcomb : E.eps ^ 2 * (E.fejerRamp α X).re ≤
          (E.C_cost + E.C_scalar / Real.log 2) * X * Real.log (2 + |α|) := by
        have harea' : E.eps ^ 2 * (E.fejerRamp α X).re ≤
            E.C_cost * X * Real.log (2 + |α|) + E.C_scalar * X := harea
        linarith
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ heps2]
      linarith
  have hPow : E.primePowSum =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) :=
    E.hFourierExtract hFejer
  have hHigher : canonicalHigherPowSum E.isRetainedPrime E.b =O[atTop]
      (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) :=
    E.hChebyshevHigher.trans sqrt_isBigO_sqrt_log_sq
  have hLogEq : canonicalPrimeLogSum E.isRetainedPrime E.b =
      fun x => E.primePowSum x - canonicalHigherPowSum E.isRetainedPrime E.b x := by
    funext x
    exact eq_sub_of_add_eq (canonicalPrimePowSum_eq_add E.isRetainedPrime E.b x).symm
  have hLogSum : canonicalPrimeLogSum E.isRetainedPrime E.b =O[atTop]
      (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) := by
    rw [hLogEq]
    exact hPow.sub hHigher
  obtain ⟨hPrime, hUnif, hDiff⟩ := E.hPartialSummation hLogSum
  exact ⟨hFejer, hPow, hPrime, hUnif, hDiff⟩

/-! ### Arbitrary-group Frobenius reciprocity and orbit trace splitting (Corollary 2.3) -/

theorem corollary_2_3_frobenius_and_orbit_split
    (F : FrobeniusReciprocityContext) (D : InducedOrbitData) (m : ℕ) :
    ((∀ v : F.V_W, (∀ s : F.HD, F.actW s v = v) → v = 0) →
      ∀ f : F.IndVec, (∀ g x : F.H, f.1 (g⁻¹ * x) = f.1 x) → f.1 = 0) ∧
    D.inducedTrace m =
      (D.fixedDimW : ℂ) * (∑ v : Fin D.numOrbits,
        if D.orbitLen v ∣ m then (D.orbitLen v : ℂ) else 0) +
      D.inducedTracePerp m ∧
    (D.fixedDimW = 0 → D.inducedTrace m = D.inducedTracePerp m) := by
  have hFrob : (∀ v : F.V_W, (∀ s : F.HD, F.actW s v = v) → v = 0) →
      ∀ f : F.IndVec, (∀ g x : F.H, f.1 (g⁻¹ * x) = f.1 x) → f.1 = 0 := by
    intro hNoFix f hfInv
    have hConst : ∀ x : F.H, f.1 x = f.1 1 := by
      intro x
      have h1 := hfInv x x
      rw [inv_mul_cancel] at h1
      exact h1.symm
    have hFix1 : ∀ s : F.HD, F.actW s (f.1 1) = f.1 1 := by
      intro s
      have heq := f.2 1 s⁻¹
      rw [inv_inv, one_mul] at heq
      rw [← heq, hConst (s⁻¹ : F.HD)]
    have hZero1 : f.1 1 = 0 := hNoFix (f.1 1) hFix1
    funext x
    rw [hConst x, hZero1]
    rfl
  have hsplit : D.inducedTrace m =
      (D.fixedDimW : ℂ) * (∑ v : Fin D.numOrbits,
        if D.orbitLen v ∣ m then (D.orbitLen v : ℂ) else 0) +
      D.inducedTracePerp m := by
    simp only [InducedOrbitData.inducedTrace, InducedOrbitData.inducedTracePerp,
      D.hSplitTrace, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · ring
    · simp
  refine ⟨hFrob, hsplit, fun h0 => ?_⟩
  rw [hsplit, h0]
  simp

/-! ### Orbit reindexing helpers and finite-deletion stability (Corollary 2.3) -/

/-- Generic single-prime orbit bijection: for `1 ≤ f` and any `M : ℕ`,
`∑_{j ∈ Icc 1 M, j * f ≤ M} g (j * f) = ∑_{m ∈ Icc 1 M, f ∣ m} g m`. -/
private lemma orbit_reindex_sum {f M : ℕ} (hf : 1 ≤ f) (g : ℕ → ℂ) :
    (∑ j ∈ Finset.Icc 1 M, if j * f ≤ M then g (j * f) else 0) =
      ∑ m ∈ Finset.Icc 1 M, if f ∣ m then g m else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun j => j * f) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), hj.2⟩,
      dvd_mul_left f j⟩
  · intro j₁ _ j₂ _ h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < f) h
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm.2 with ⟨j, rfl⟩
    have hjPos : 1 ≤ j := by
      by_contra hj0
      have : j = 0 := by omega
      subst this
      simp at hm
    have hjLe : j ≤ M := le_trans (Nat.le_mul_of_pos_left j (by omega : 0 < f)) hm.1.2
    refine ⟨j, ?_, mul_comm j f⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hjPos, hjLe⟩, ?_⟩
    rw [mul_comm]
    exact hm.1.2
  · intro _ _
    rfl

private lemma placeFejerRamp_empty (F : FieldPrimeContext) (α X : ℝ) :
    F.placeFejerRamp ∅ α X = F.induced.fejerRamp α X := by
  classical
  simp only [FieldPrimeContext.placeFejerRamp, PrimeEstimateContext.fejerRamp, canonicalFejerRamp,
    Finset.notMem_empty, not_false_eq_true, Finset.filter_true]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [retainedPrimesLe, Finset.mem_filter, Finset.mem_range] at hp
  set M := ⌊X / Real.log 2⌋₊ + 1
  have hR : (∑ m ∈ Finset.Icc 1 M,
        if (m : ℝ) * Real.log (p : ℝ) < X then
          (((X - (m : ℝ) * Real.log (p : ℝ)) * Real.log (p : ℝ) : ℝ) : ℂ) * F.induced.b p m *
            Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) *
              (((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))
        else 0) =
      ∑ v ∈ F.placesAbove p, ∑ m ∈ Finset.Icc 1 M,
        if F.resDeg v ∣ m then
          (if (m : ℝ) * Real.log (p : ℝ) < X then
            (((X - (m : ℝ) * Real.log (p : ℝ)) * ((F.resDeg v : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) *
              F.bD v (m / F.resDeg v) *
              Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) *
                (((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))
          else 0)
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [F.hInducedOrbit p hp.2.1 hp.2.2 m (Finset.mem_Icc.mp hm).1]
    by_cases hlt : (m : ℝ) * Real.log (p : ℝ) < X
    · simp only [hlt, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs
      · push_cast; ring
      · simp
    · simp [hlt]
  rw [hR]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hfv : 1 ≤ F.resDeg v := F.hResDegPos v
  rw [← orbit_reindex_sum hfv]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlogq : Real.log ((p ^ F.resDeg v : ℕ) : ℝ) = (F.resDeg v : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hmul_cast : ((j * F.resDeg v : ℕ) : ℝ) * Real.log (p : ℝ) =
      (j : ℝ) * Real.log ((p ^ F.resDeg v : ℕ) : ℝ) := by
    rw [hlogq]; push_cast; ring
  rw [Nat.mul_div_cancel j (by omega : 0 < F.resDeg v), hmul_cast]
  by_cases hle : j * F.resDeg v ≤ M
  · simp [hle]
  · simp [hle]

private lemma placePowSum_empty (F : FieldPrimeContext) (x : ℝ) :
    F.placePowSum ∅ x = F.induced.primePowSum x := by
  classical
  simp only [FieldPrimeContext.placePowSum, PrimeEstimateContext.primePowSum, canonicalPrimePowSum,
    Finset.notMem_empty, not_false_eq_true, Finset.filter_true]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [retainedPrimesLe, Finset.mem_filter, Finset.mem_range] at hp
  set M := ⌊Real.log x / Real.log 2⌋₊ + 1
  have hR : (∑ m ∈ Finset.Icc 1 M,
        if (p : ℝ) ^ m ≤ x then ((Real.log (p : ℝ) : ℝ) : ℂ) * F.induced.b p m else 0) =
      ∑ v ∈ F.placesAbove p, ∑ m ∈ Finset.Icc 1 M,
        if F.resDeg v ∣ m then
          (if (p : ℝ) ^ m ≤ x then
            (((F.resDeg v : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ) * F.bD v (m / F.resDeg v)
          else 0)
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [F.hInducedOrbit p hp.2.1 hp.2.2 m (Finset.mem_Icc.mp hm).1]
    by_cases hle : (p : ℝ) ^ m ≤ x
    · simp only [hle, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs
      · push_cast; ring
      · simp
    · simp [hle]
  rw [hR]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hfv : 1 ≤ F.resDeg v := F.hResDegPos v
  rw [← orbit_reindex_sum hfv]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlogq : Real.log ((p ^ F.resDeg v : ℕ) : ℝ) = (F.resDeg v : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hpow : ((p ^ F.resDeg v : ℕ) : ℝ) ^ j = (p : ℝ) ^ (j * F.resDeg v) := by
    rw [Nat.cast_pow, ← pow_mul, mul_comm]
  rw [Nat.mul_div_cancel j (by omega : 0 < F.resDeg v), ← hpow]
  by_cases hle1 : j * F.resDeg v ≤ M
  · simp [hle1]
  · simp [hle1]

private lemma placeLogEulerPartial_empty (F : FieldPrimeContext) (N : ℕ) (s : ℂ) :
    F.placeLogEulerPartial ∅ N s = F.induced.logEulerPartial N s := by
  classical
  simp only [FieldPrimeContext.placeLogEulerPartial, PrimeEstimateContext.logEulerPartial,
    canonicalLogEulerPartial, Finset.notMem_empty, not_false_eq_true, Finset.filter_true]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [retainedPrimesLe, Finset.mem_filter, Finset.mem_range] at hp
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.1.pos
  have hR : (∑ m ∈ Finset.Icc 1 N, F.induced.b p m * ((p : ℂ) ^ (-((m : ℂ) * s))) / (m : ℂ)) =
      ∑ v ∈ F.placesAbove p, ∑ m ∈ Finset.Icc 1 N,
        if F.resDeg v ∣ m then
          ((F.resDeg v : ℂ) * F.bD v (m / F.resDeg v)) *
            ((p : ℂ) ^ (-((m : ℂ) * s))) / (m : ℂ)
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [F.hInducedOrbit p hp.2.1 hp.2.2 m (Finset.mem_Icc.mp hm).1]
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [hR]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hfv : 1 ≤ F.resDeg v := F.hResDegPos v
  rw [← orbit_reindex_sum hfv]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  by_cases hle : j * F.resDeg v ≤ N
  · simp only [hle, ↓reduceIte, Nat.mul_div_cancel j (by omega : 0 < F.resDeg v)]
    have hfvC : (F.resDeg v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcpow : (((p ^ F.resDeg v : ℕ) : ℂ) ^ (-((j : ℂ) * s))) =
        (p : ℂ) ^ (-(((j * F.resDeg v : ℕ) : ℂ) * s)) := by
      have h1 : ((p ^ F.resDeg v : ℕ) : ℂ) = (((p ^ F.resDeg v : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      have h2 : (p : ℂ) = ((p : ℝ) : ℂ) := by push_cast; rfl
      have hp1 : (((p ^ F.resDeg v : ℕ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr (pow_pos hp.2.1.pos _)).ne'
      have hp2 : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpPos.ne'
      rw [h1, h2, Complex.cpow_def_of_ne_zero hp1, Complex.cpow_def_of_ne_zero hp2,
        ← Complex.ofReal_log (Nat.cast_nonneg _), ← Complex.ofReal_log hpPos.le,
        Nat.cast_pow, Real.log_pow]
      congr 1
      push_cast
      ring
    rw [hcpow]
    push_cast
    field_simp [hfvC]
  · simp [hle]

/-- Single-place geometric-series `O(X)` Fejer ramp bound for `q ≥ 2` and `‖b j‖ ≤ B`. -/
private lemma single_place_fejer_geom_bound (q : ℕ) (hq : 2 ≤ q) (B : ℝ) (hB : 0 ≤ B)
    (b : ℕ → ℂ) (hb : ∀ j, ‖b j‖ ≤ B) (α X : ℝ) (hX : 0 ≤ X) (M : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    let logq : ℝ := Real.log (q : ℝ)
    let r : ℝ := ((q : ℝ) ^ (-(1 / 2 : ℝ)))
    ‖∑ j ∈ Finset.Icc 1 M,
      if P j ∧ (j : ℝ) * logq < X then
        (((X - (j : ℝ) * logq) * logq : ℝ) : ℂ) * b j *
          Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (((j : ℝ) * logq : ℝ) : ℂ))
      else 0‖
    ≤ (B * logq / (1 - r)) * X := by
  intro logq r
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by linarith
  have hlogq_pos : 0 < logq := Real.log_pos hq_gt1
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos _
  have hr_lt1 : r < 1 := by
    dsimp [r]
    rw [Real.rpow_neg hq_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq_gt1 (by norm_num))
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hexp_norm : ∀ j : ℕ,
      ‖Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (((j : ℝ) * logq : ℝ) : ℂ))‖ =
        r ^ j := by
    intro j
    rw [Complex.norm_exp]
    have hre : (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (((j : ℝ) * logq : ℝ) : ℂ)).re =
        -((j : ℝ) * logq) / 2 := by
      simp [Complex.mul_re, Complex.add_re, Complex.add_im]
      ring
    rw [hre]
    dsimp [r, logq]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, Real.rpow_def_of_pos hq_pos]
    congr 1
    ring
  calc ‖∑ j ∈ Finset.Icc 1 M,
          if P j ∧ (j : ℝ) * logq < X then
            (((X - (j : ℝ) * logq) * logq : ℝ) : ℂ) * b j *
              Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (((j : ℝ) * logq : ℝ) : ℂ))
          else 0‖
      ≤ ∑ j ∈ Finset.Icc 1 M,
          ‖if P j ∧ (j : ℝ) * logq < X then
            (((X - (j : ℝ) * logq) * logq : ℝ) : ℂ) * b j *
              Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (((j : ℝ) * logq : ℝ) : ℂ))
          else 0‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 M, (X * logq * B) * r ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hc : P j ∧ (j : ℝ) * logq < X
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn)]
          have hdiff_nn : 0 ≤ X - (j : ℝ) * logq := by linarith [hc.2]
          have hdiff_le : X - (j : ℝ) * logq ≤ X := by
            have : 0 ≤ (j : ℝ) * logq := mul_nonneg (Nat.cast_nonneg j) hlogq_pos.le
            linarith
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg hdiff_nn hlogq_pos.le), hexp_norm j]
          have h1 : (X - (j : ℝ) * logq) * logq ≤ X * logq :=
            mul_le_mul_of_nonneg_right hdiff_le hlogq_pos.le
          have h2 : (X - (j : ℝ) * logq) * logq * ‖b j‖ ≤ X * logq * B :=
            mul_le_mul h1 (hb j) (norm_nonneg _) (mul_nonneg hX hlogq_pos.le)
          exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hr_pos.le j)
        · simp only [hc, ↓reduceIte, norm_zero]
          positivity
    _ = (X * logq * B) * ∑ j ∈ Finset.Icc 1 M, r ^ j := by rw [Finset.mul_sum]
    _ ≤ (X * logq * B) * (1 / (1 - r)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hgeom : ∑ j ∈ Finset.Icc 1 M, r ^ j ≤ ∑ j ∈ Finset.range (M + 1), r ^ j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hr_pos.le _)
          intro j hj
          rw [Finset.mem_Icc] at hj
          rw [Finset.mem_range]
          omega
        have hsum : ∑ j ∈ Finset.range (M + 1), r ^ j = (1 - r ^ (M + 1)) / (1 - r) := by
          rw [geom_sum_eq hr_lt1.ne]
          have h1 : r - 1 = -(1 - r) := by ring
          have h2 : r ^ (M + 1) - 1 = -(1 - r ^ (M + 1)) := by ring
          rw [h1, h2, neg_div_neg_eq]
        have hle1 : (1 - r ^ (M + 1)) / (1 - r) ≤ 1 / (1 - r) := by
          apply div_le_div_of_nonneg_right _ h1mr_pos.le
          linarith [pow_nonneg hr_pos.le (M + 1)]
        linarith
    _ = (B * logq / (1 - r)) * X := by ring

/-- Helper: each place `v ∈ S'` appears in `F.placesAbove p` for at most the single prime
`p = F.ratPrime v`, so summing any nonnegative term over `p ∈ primes` and `v ∈ (placesAbove p) ∩ S'`
is bounded by summing over `v ∈ S'`. -/
private lemma sum_primes_filter_mem_le (F : FieldPrimeContext) (S' : Finset F.Place)
    (primes : Finset ℕ) (g : F.Place → ℝ) (hg : ∀ v, 0 ≤ g v) :
    (∑ p ∈ primes, ∑ v ∈ (F.placesAbove p).filter (fun v => v ∈ S'), g v) ≤
      ∑ v ∈ S', g v := by
  have h1 : ∀ p ∈ primes,
      (∑ v ∈ (F.placesAbove p).filter (fun v => v ∈ S'), g v) ≤
        ∑ v ∈ S'.filter (fun v => F.ratPrime v = p), g v := by
    intro p _
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hg v)
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hv.2, F.hPlacesRatPrime p v hv.1⟩
  calc ∑ p ∈ primes, ∑ v ∈ (F.placesAbove p).filter (fun v => v ∈ S'), g v
      ≤ ∑ p ∈ primes, ∑ v ∈ S'.filter (fun v => F.ratPrime v = p), g v :=
        Finset.sum_le_sum h1
    _ = ∑ v ∈ S'.filter (fun v => F.ratPrime v ∈ primes), g v := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := S'.filter (fun v => F.ratPrime v ∈ primes))
          (t := primes) (g := F.ratPrime)]
        · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr ?_ (fun _ _ => rfl)
          ext v
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hp⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
        · intro v hv
          exact (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v ∈ S', g v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun v _ _ => hg v)

theorem corollary_2_3_field_estimates (F : FieldPrimeContext) (S' : Finset F.Place) :
    (∀ α X, F.placeFejerRamp ∅ α X = F.induced.fejerRamp α X) ∧
    (∀ x, F.placePowSum ∅ x = F.induced.primePowSum x) ∧
    (∀ N s, F.placeLogEulerPartial ∅ N s = F.induced.logEulerPartial N s) ∧
    (∃ C_W : ℝ, 0 ≤ C_W ∧ ∀ α : ℝ, ∀ X : ℝ, 1 ≤ X →
      (F.placeFejerRamp S' α X).re ≤ C_W * X * Real.log (2 + |α|)) ∧
    F.placePowSum S' =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) ∧
    F.placePrimeSum S' =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) ∧
    (∀ K : Set ℂ, K ⊆ HalfPlaneGt ((1 : ℝ) / 2) → IsCompact K →
      TendstoUniformlyOn (F.placeLogEulerPartial S')
        (fun u => F.induced.logEulerLimit u - F.deletedLogLimit S' u) atTop K) ∧
    HolomorphicUnitOn
      (fun u => Complex.exp (F.induced.logEulerLimit u - F.deletedLogLimit S' u))
      (HalfPlaneGt ((1 : ℝ) / 2)) := by
  have hInd := theorem_2_2_prime_estimates F.induced
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hFejer0 := placeFejerRamp_empty F
  have hPow0 := placePowSum_empty F
  have hLog0 := placeLogEulerPartial_empty F
  -- Part 4: Fejer bound with arbitrary finite deletion S'
  have hFejerS' : ∃ C_W : ℝ, 0 ≤ C_W ∧ ∀ α : ℝ, ∀ X : ℝ, 1 ≤ X →
      (F.placeFejerRamp S' α X).re ≤ C_W * X * Real.log (2 + |α|) := by
    rcases hInd.1 with ⟨C_U, hCU0, hCU⟩
    let cPlace : F.Place → ℝ := fun v =>
      if hq : 2 ≤ F.placeNorm v then
        F.traceBound * Real.log (F.placeNorm v : ℝ) /
          (1 - (F.placeNorm v : ℝ) ^ (-(1 / 2 : ℝ)))
      else 0
    have hcPlace_nn : ∀ v : F.Place, 0 ≤ cPlace v := by
      intro v
      dsimp [cPlace]
      split_ifs with hq
      · have hq_gt1 : (1 : ℝ) < (F.placeNorm v : ℝ) := by
          have : (2 : ℝ) ≤ (F.placeNorm v : ℝ) := by exact_mod_cast hq
          linarith
        have hlog_nn : 0 ≤ Real.log (F.placeNorm v : ℝ) := (Real.log_pos hq_gt1).le
        have hr_lt1 : (F.placeNorm v : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
          rw [Real.rpow_neg (by linarith)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq_gt1 (by norm_num))
        exact div_nonneg (mul_nonneg F.hTraceBoundNonneg hlog_nn) (sub_pos.mpr hr_lt1).le
      · exact le_rfl
    let C_del : ℝ := ∑ v ∈ S', cPlace v
    have hCdel_nn : 0 ≤ C_del := Finset.sum_nonneg fun v _ => hcPlace_nn v
    refine ⟨C_U + C_del / Real.log 2,
      add_nonneg hCU0 (div_nonneg hCdel_nn hlog2.le), fun α X hX => ?_⟩
    have hX0 : 0 ≤ X := by linarith
    -- Split placeFejerRamp ∅ = placeFejerRamp S' + deletedRamp
    let deletedRamp : ℂ :=
      ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊Real.exp X⌋₊,
        ∑ v ∈ (F.placesAbove p).filter (fun v => v ∈ S'),
          ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
            if j * F.resDeg v ≤ ⌊X / Real.log 2⌋₊ + 1 ∧
                (j : ℝ) * Real.log ((p ^ F.resDeg v : ℕ) : ℝ) < X then
              (((X - (j : ℝ) * Real.log ((p ^ F.resDeg v : ℕ) : ℝ)) *
                Real.log ((p ^ F.resDeg v : ℕ) : ℝ) : ℝ) : ℂ) *
                F.bD v j *
                Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) *
                  (((j : ℝ) * Real.log ((p ^ F.resDeg v : ℕ) : ℝ) : ℝ) : ℂ))
            else 0
    have hSplitRamp : F.placeFejerRamp S' α X = F.placeFejerRamp ∅ α X - deletedRamp := by
      apply eq_sub_of_add_eq
      simp only [FieldPrimeContext.placeFejerRamp, deletedRamp,
        Finset.notMem_empty, not_false_eq_true, Finset.filter_true, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [add_comm]
      exact Finset.sum_filter_add_sum_filter_not (F.placesAbove p) (fun v => v ∈ S') _
    have hDelNorm : ‖deletedRamp‖ ≤ C_del * X := by
      calc ‖deletedRamp‖
          ≤ ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊Real.exp X⌋₊,
              ∑ v ∈ (F.placesAbove p).filter (fun v => v ∈ S'),
                ‖∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
                  if j * F.resDeg v ≤ ⌊X / Real.log 2⌋₊ + 1 ∧
                      (j : ℝ) * Real.log ((p ^ F.resDeg v : ℕ) : ℝ) < X then
                    (((X - (j : ℝ) * Real.log ((p ^ F.resDeg v : ℕ) : ℝ)) *
                      Real.log ((p ^ F.resDeg v : ℕ) : ℝ) : ℝ) : ℂ) *
                      F.bD v j *
                      Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) *
                        (((j : ℝ) * Real.log ((p ^ F.resDeg v : ℕ) : ℝ) : ℝ) : ℂ))
                  else 0‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
        _ ≤ ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊Real.exp X⌋₊,
              ∑ v ∈ (F.placesAbove p).filter (fun v => v ∈ S'), cPlace v * X := by
            refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun v hv => ?_
            simp only [retainedPrimesLe, Finset.mem_filter, Finset.mem_range] at hp
            rw [Finset.mem_filter] at hv
            have hrat : F.ratPrime v = p := F.hPlacesRatPrime p v hv.1
            have hqEq : F.placeNorm v = p ^ F.resDeg v := by
              simp [FieldPrimeContext.placeNorm, hrat]
            have hq2 : 2 ≤ F.placeNorm v := by
              rw [hqEq]
              calc 2 ≤ p := hp.2.1.two_le
                _ = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ F.resDeg v := Nat.pow_le_pow_right hp.2.1.pos (F.hResDegPos v)
            have hcEq : cPlace v = F.traceBound * Real.log (F.placeNorm v : ℝ) /
                (1 - (F.placeNorm v : ℝ) ^ (-(1 / 2 : ℝ))) := dite_eq_left hq2
            rw [hcEq, hqEq]
            exact single_place_fejer_geom_bound (p ^ F.resDeg v) (hqEq ▸ hq2)
              F.traceBound F.hTraceBoundNonneg (F.bD v) (F.hTraceBound v) α X hX0
              (⌊X / Real.log 2⌋₊ + 1) (fun j => j * F.resDeg v ≤ ⌊X / Real.log 2⌋₊ + 1)
        _ ≤ ∑ v ∈ S', cPlace v * X :=
            sum_primes_filter_mem_le F S' _ (fun v => cPlace v * X)
              (fun v => mul_nonneg (hcPlace_nn v) hX0)
        _ = C_del * X := by rw [← Finset.sum_mul]
    have hNegRe : (-deletedRamp).re ≤ C_del * X := by
      have h1 : (-deletedRamp).re ≤ ‖-deletedRamp‖ := Complex.re_le_norm _
      rw [norm_neg] at h1
      linarith
    have hlogα : Real.log 2 ≤ Real.log (2 + |α|) := log_two_le_log_two_add_abs α
    have hsc : C_del * X ≤ (C_del / Real.log 2) * X * Real.log (2 + |α|) := by
      have h1 : 1 ≤ Real.log (2 + |α|) / Real.log 2 := (one_le_div hlog2).mpr hlogα
      have h2 : C_del * X * 1 ≤ C_del * X * (Real.log (2 + |α|) / Real.log 2) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hCdel_nn hX0)
      calc C_del * X = C_del * X * 1 := (mul_one _).symm
        _ ≤ C_del * X * (Real.log (2 + |α|) / Real.log 2) := h2
        _ = (C_del / Real.log 2) * X * Real.log (2 + |α|) := by ring
    rw [hSplitRamp, sub_eq_add_neg, Complex.add_re, hFejer0]
    linarith [hCU α X hX]
  -- Part 5: placePowSum S' =O[atTop] (√x log^2(2x))
  have hPowEmptyO : F.placePowSum ∅ =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) := by
    have hEq : F.placePowSum ∅ = F.induced.primePowSum := funext hPow0
    rw [hEq]
    exact hInd.2.1
  have hPowS'O : F.placePowSum S' =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) := by
    let delPow : ℝ → ℂ := fun x =>
      ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊x⌋₊,
        ∑ v ∈ (F.placesAbove p).filter (fun v => v ∈ S'),
          ∑ j ∈ Finset.Icc 1 (⌊Real.log x / Real.log 2⌋₊ + 1),
            if j * F.resDeg v ≤ ⌊Real.log x / Real.log 2⌋₊ + 1 ∧ ((p ^ F.resDeg v : ℕ) : ℝ) ^ j ≤ x then
              ((Real.log ((p ^ F.resDeg v : ℕ) : ℝ) : ℝ) : ℂ) * F.bD v j
            else 0
    have hSplitPow : F.placePowSum S' = fun x => F.placePowSum ∅ x - delPow x := by
      funext x
      apply eq_sub_of_add_eq
      simp only [FieldPrimeContext.placePowSum, delPow,
        Finset.notMem_empty, not_false_eq_true, Finset.filter_true, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [add_comm]
      exact Finset.sum_filter_add_sum_filter_not (F.placesAbove p) (fun v => v ∈ S') _
    have hDelPowO : delPow =O[atTop] (fun x : ℝ => (Real.log (2 * x)) ^ 2) := by
      refine Asymptotics.IsBigO.of_bound ((S'.card : ℝ) * F.traceBound * (2 / Real.log 2)) ?_
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx1 : (1 : ℝ) ≤ x := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have hxPos : 0 < x := by linarith
      have h2x : Real.exp 1 ≤ 2 * x := by
        have : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
        linarith
      have hlog2x_ge1 : 1 ≤ Real.log (2 * x) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (2 * x) := Real.log_le_log (Real.exp_pos 1) h2x
      have hlogx_le : Real.log x ≤ Real.log (2 * x) :=
        Real.log_le_log hxPos (by linarith)
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
      have hcard_Icc : ((⌊Real.log x / Real.log 2⌋₊ + 1 : ℕ) : ℝ) ≤
          (2 / Real.log 2) * Real.log (2 * x) := by
        have hfl : (⌊Real.log x / Real.log 2⌋₊ : ℝ) ≤ Real.log x / Real.log 2 :=
          Nat.floor_le (div_nonneg hlogx_nn hlog2.le)
        have h1_le : (1 : ℝ) ≤ Real.log (2 * x) / Real.log 2 := by
          have hlog2_le1 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          rw [le_div_iff₀ hlog2]
          linarith
        push_cast
        have hdiv_le : Real.log x / Real.log 2 ≤ Real.log (2 * x) / Real.log 2 :=
          div_le_div_of_nonneg_right hlogx_le hlog2.le
        calc (⌊Real.log x / Real.log 2⌋₊ : ℝ) + 1
            ≤ Real.log (2 * x) / Real.log 2 + Real.log (2 * x) / Real.log 2 := by linarith
          _ = (2 / Real.log 2) * Real.log (2 * x) := by ring
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖delPow x‖
          ≤ ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊x⌋₊,
              ∑ v ∈ (F.placesAbove p).filter (fun v => v ∈ S'),
                ∑ j ∈ Finset.Icc 1 (⌊Real.log x / Real.log 2⌋₊ + 1),
                  ‖if j * F.resDeg v ≤ ⌊Real.log x / Real.log 2⌋₊ + 1 ∧
                      ((p ^ F.resDeg v : ℕ) : ℝ) ^ j ≤ x then
                    ((Real.log ((p ^ F.resDeg v : ℕ) : ℝ) : ℝ) : ℂ) * F.bD v j
                  else 0‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => norm_sum_le _ _))
        _ ≤ ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊x⌋₊,
              ∑ v ∈ (F.placesAbove p).filter (fun v => v ∈ S'),
                ((⌊Real.log x / Real.log 2⌋₊ + 1 : ℕ) : ℝ) * (Real.log (2 * x) * F.traceBound) := by
            refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun v _ => ?_
            simp only [retainedPrimesLe, Finset.mem_filter, Finset.mem_range] at hp
            calc ∑ j ∈ Finset.Icc 1 (⌊Real.log x / Real.log 2⌋₊ + 1),
                    ‖if j * F.resDeg v ≤ ⌊Real.log x / Real.log 2⌋₊ + 1 ∧
                        ((p ^ F.resDeg v : ℕ) : ℝ) ^ j ≤ x then
                      ((Real.log ((p ^ F.resDeg v : ℕ) : ℝ) : ℝ) : ℂ) * F.bD v j
                    else 0‖
                ≤ ∑ _j ∈ Finset.Icc 1 (⌊Real.log x / Real.log 2⌋₊ + 1),
                    (Real.log (2 * x) * F.traceBound) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  rw [Finset.mem_Icc] at hj
                  by_cases hc : j * F.resDeg v ≤ ⌊Real.log x / Real.log 2⌋₊ + 1 ∧
                      ((p ^ F.resDeg v : ℕ) : ℝ) ^ j ≤ x
                  · rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn), norm_mul, Complex.norm_real]
                    have hq_ge2 : (2 : ℝ) ≤ ((p ^ F.resDeg v : ℕ) : ℝ) := by
                      have : 2 ≤ p ^ F.resDeg v := le_trans hp.2.1.two_le
                        (by simpa [pow_one] using Nat.pow_le_pow_right hp.2.1.pos (F.hResDegPos v))
                      exact_mod_cast this
                    have hq_le_x : ((p ^ F.resDeg v : ℕ) : ℝ) ≤ x := by
                      have h1 : ((p ^ F.resDeg v : ℕ) : ℝ) ^ 1 ≤ ((p ^ F.resDeg v : ℕ) : ℝ) ^ j :=
                        pow_le_pow_right₀ (by linarith) hj.1
                      simpa using le_trans h1 hc.2
                    have hlogq_nn : 0 ≤ Real.log ((p ^ F.resDeg v : ℕ) : ℝ) :=
                      Real.log_nonneg (by linarith)
                    have hlogq_le : Real.log ((p ^ F.resDeg v : ℕ) : ℝ) ≤ Real.log (2 * x) :=
                      le_trans (Real.log_le_log (by linarith) hq_le_x) hlogx_le
                    rw [Real.norm_of_nonneg hlogq_nn]
                    exact mul_le_mul hlogq_le (F.hTraceBound v j) (norm_nonneg _) (by linarith)
                  · simp only [hc, ↓reduceIte, norm_zero]
                    exact mul_nonneg (by linarith) F.hTraceBoundNonneg
              _ = ((⌊Real.log x / Real.log 2⌋₊ + 1 : ℕ) : ℝ) * (Real.log (2 * x) * F.traceBound) := by
                  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                  simp
        _ ≤ ∑ _v ∈ S',
              ((⌊Real.log x / Real.log 2⌋₊ + 1 : ℕ) : ℝ) * (Real.log (2 * x) * F.traceBound) :=
            sum_primes_filter_mem_le F S' _ _ (fun _ => by
              exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) F.hTraceBoundNonneg))
        _ = (S'.card : ℝ) *
              (((⌊Real.log x / Real.log 2⌋₊ + 1 : ℕ) : ℝ) * (Real.log (2 * x) * F.traceBound)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S'.card : ℝ) *
              (((2 / Real.log 2) * Real.log (2 * x)) * (Real.log (2 * x) * F.traceBound)) := by
            have h1 : 0 ≤ (S'.card : ℝ) := Nat.cast_nonneg _
            have h2 : 0 ≤ Real.log (2 * x) * F.traceBound :=
              mul_nonneg (by linarith) F.hTraceBoundNonneg
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_Icc h2) h1
        _ = (S'.card : ℝ) * F.traceBound * (2 / Real.log 2) * (Real.log (2 * x)) ^ 2 := by ring
    rw [hSplitPow]
    exact hPowEmptyO.sub (hDelPowO.trans log_sq_isBigO_sqrt_log_sq)
  -- Part 6: placePrimeSum S' =O[atTop] (√x log(2x))
  have hPrimeEmptyO : F.placePrimeSum ∅ =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) := by
    let placeLog : ℝ → ℂ := fun x =>
      ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊x⌋₊,
        ∑ v ∈ F.placesAbove p,
          if ((p ^ F.resDeg v : ℕ) : ℝ) ≤ x then
            ((Real.log ((p ^ F.resDeg v : ℕ) : ℝ) : ℝ) : ℂ) * F.bD v 1
          else 0
    let placeHigh : ℝ → ℂ := fun x =>
      ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊x⌋₊,
        ∑ v ∈ F.placesAbove p,
          ∑ j ∈ Finset.Icc 2 (⌊Real.log x / Real.log 2⌋₊ + 1),
            if ((p ^ F.resDeg v : ℕ) : ℝ) ^ j ≤ x then
              ((Real.log ((p ^ F.resDeg v : ℕ) : ℝ) : ℝ) : ℂ) * F.bD v j
            else 0
    -- For x ≥ 1, `j * f_v ≤ ⌊log x / log 2⌋₊ + 1` is automatic from `(p^f_v)^j ≤ x`!
    have hDecompEv : ∀ᶠ x : ℝ in atTop, F.placePowSum ∅ x = placeLog x + placeHigh x := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      simp only [FieldPrimeContext.placePowSum, placeLog, placeHigh,
        Finset.notMem_empty, not_false_eq_true, Finset.filter_true, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [retainedPrimesLe, Finset.mem_filter, Finset.mem_range] at hp
      refine Finset.sum_congr rfl fun v _ => ?_
      have hauto : ∀ j : ℕ, 1 ≤ j → ((p ^ F.resDeg v : ℕ) : ℝ) ^ j ≤ x →
          j * F.resDeg v ≤ ⌊Real.log x / Real.log 2⌋₊ + 1 := by
        intro j _ hpow
        have h2pow : (2 : ℝ) ^ (j * F.resDeg v) ≤ x := by
          have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.1.two_le
          calc (2 : ℝ) ^ (j * F.resDeg v)
              ≤ (p : ℝ) ^ (j * F.resDeg v) := pow_le_pow_left₀ (by norm_num) h2p _
            _ = ((p ^ F.resDeg v : ℕ) : ℝ) ^ j := by rw [Nat.cast_pow, ← pow_mul, mul_comm]
            _ ≤ x := hpow
        have hlog_ineq : ((j * F.resDeg v : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
          have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j * F.resDeg v)) h2pow
          simpa [Real.log_pow] using this
        have hdiv : ((j * F.resDeg v : ℕ) : ℝ) ≤ Real.log x / Real.log 2 :=
          (le_div_iff₀ hlog2).mpr hlog_ineq
        have hlefl : j * F.resDeg v ≤ ⌊Real.log x / Real.log 2⌋₊ :=
          Nat.le_floor hdiv
        omega
      rw [Icc_one_eq_insert_two, Finset.sum_insert (by simp)]
      congr 1
      · by_cases hle : ((p ^ F.resDeg v : ℕ) : ℝ) ≤ x
        · have ha := hauto 1 le_rfl (by simpa using hle)
          rw [one_mul] at ha
          rw [pow_one, one_mul, ite_eq_left_iff.mpr (fun hn => absurd ⟨ha, hle⟩ hn),
            ite_eq_left_iff.mpr (fun hn => absurd hle hn)]
        · rw [pow_one, one_mul, ite_eq_right_iff.mpr (fun h => absurd h.2 hle),
            ite_eq_right_iff.mpr (fun h => absurd h hle)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        by_cases hle : ((p ^ F.resDeg v : ℕ) : ℝ) ^ j ≤ x
        · have ha := hauto j (by omega) hle
          rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨ha, hle⟩ hn),
            ite_eq_left_iff.mpr (fun hn => absurd hle hn)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hle),
            ite_eq_right_iff.mpr (fun h => absurd h hle)]
    have hHighO : placeHigh =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) :=
      F.hPlaceHigherBound.trans (sqrt_isBigO_sqrt_log_sq.const_mul_left (F.degD : ℝ))
    have hLogO : placeLog =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) := by
      have hEqEv : placeLog =ᶠ[atTop] fun x => F.placePowSum ∅ x - placeHigh x := by
        filter_upwards [hDecompEv] with x hx
        exact eq_sub_of_add_eq hx.symm
      exact (hPowEmptyO.sub hHighO).congr' hEqEv.symm EventuallyEq.rfl
    have hRes := F.hPlacePartialSum hLogO
    have hPrimeEq : F.placePrimeSum ∅ = fun x =>
        ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊x⌋₊,
          ∑ v ∈ F.placesAbove p,
            if ((p ^ F.resDeg v : ℕ) : ℝ) ≤ x then F.bD v 1 else 0 := by
      funext x
      simp [FieldPrimeContext.placePrimeSum]
    rw [hPrimeEq]
    exact hRes
  have hPrimeS'O : F.placePrimeSum S' =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) := by
    let delPrime : ℝ → ℂ := fun x =>
      ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊x⌋₊,
        ∑ v ∈ (F.placesAbove p).filter (fun v => v ∈ S'),
          if ((p ^ F.resDeg v : ℕ) : ℝ) ≤ x then F.bD v 1 else 0
    have hSplitPrime : F.placePrimeSum S' = fun x => F.placePrimeSum ∅ x - delPrime x := by
      funext x
      apply eq_sub_of_add_eq
      simp only [FieldPrimeContext.placePrimeSum, delPrime,
        Finset.notMem_empty, not_false_eq_true, Finset.filter_true, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [add_comm]
      exact Finset.sum_filter_add_sum_filter_not (F.placesAbove p) (fun v => v ∈ S') _
    have hDelPrimeO : delPrime =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound ((S'.card : ℝ) * F.traceBound) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1), mul_one]
      calc ‖delPrime x‖
          ≤ ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊x⌋₊,
              ∑ v ∈ (F.placesAbove p).filter (fun v => v ∈ S'),
                ‖if ((p ^ F.resDeg v : ℕ) : ℝ) ≤ x then F.bD v 1 else 0‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
        _ ≤ ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊x⌋₊,
              ∑ _v ∈ (F.placesAbove p).filter (fun v => v ∈ S'), F.traceBound := by
            refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun v _ => ?_
            split_ifs
            · exact F.hTraceBound v 1
            · simp [F.hTraceBoundNonneg]
        _ ≤ ∑ _v ∈ S', F.traceBound :=
            sum_primes_filter_mem_le F S' _ (fun _ => F.traceBound) (fun _ => F.hTraceBoundNonneg)
        _ = (S'.card : ℝ) * F.traceBound := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hSplitPrime]
    exact hPrimeEmptyO.sub (hDelPrimeO.trans one_isBigO_sqrt_log)
  -- Part 7 & 8: locally uniform convergence & holomorphic unit with finite deletion S'
  have hLogSplit : ∀ N s,
      F.placeLogEulerPartial S' N s =
        F.induced.logEulerPartial N s -
          ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime N,
            ∑ v ∈ (F.placesAbove p).filter (fun v => v ∈ S'),
              ∑ j ∈ Finset.Icc 1 N,
                if j * F.resDeg v ≤ N then
                  F.bD v j * (((p ^ F.resDeg v : ℕ) : ℂ) ^ (-((j : ℂ) * s))) / (j : ℂ)
                else 0 := by
    intro N s
    rw [← hLog0 N s]
    apply eq_sub_of_add_eq
    simp only [FieldPrimeContext.placeLogEulerPartial,
      Finset.notMem_empty, not_false_eq_true, Finset.filter_true, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [add_comm]
    exact Finset.sum_filter_add_sum_filter_not (F.placesAbove p) (fun v => v ∈ S') _
  have hUnifS' : ∀ K : Set ℂ, K ⊆ HalfPlaneGt ((1 : ℝ) / 2) → IsCompact K →
      TendstoUniformlyOn (F.placeLogEulerPartial S')
        (fun u => F.induced.logEulerLimit u - F.deletedLogLimit S' u) atTop K := by
    intro K hK hKcomp
    have h1 := hInd.2.2.2.1 K hK hKcomp
    have h2 := (F.hDeletedLogLimit S').1 K hK hKcomp
    have hsub := h1.sub h2
    have hEqFn : F.placeLogEulerPartial S' = fun N s =>
        F.induced.logEulerPartial N s -
          ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime N,
            ∑ v ∈ (F.placesAbove p).filter (fun v => v ∈ S'),
              ∑ j ∈ Finset.Icc 1 N,
                if j * F.resDeg v ≤ N then
                  F.bD v j * (((p ^ F.resDeg v : ℕ) : ℂ) ^ (-((j : ℂ) * s))) / (j : ℂ)
                else 0 := by
      funext N s
      exact hLogSplit N s
    rw [hEqFn]
    exact hsub
  have hHolUnit : HolomorphicUnitOn
      (fun u => Complex.exp (F.induced.logEulerLimit u - F.deletedLogLimit S' u))
      (HalfPlaneGt ((1 : ℝ) / 2)) :=
    ⟨(hInd.2.2.2.2.sub (F.hDeletedLogLimit S').2).cexp, fun _ _ => Complex.exp_ne_zero _⟩
  exact ⟨hFejer0, hPow0, hLog0, hFejerS', hPowS'O, hPrimeS'O, hUnifS', hHolUnit⟩

/-! ### Rev 13 Application: Expected-Cost Independent-Band Prefix-Retention Profile Construction (Theorem 2.2) -/

private lemma unitary_frame_entry_sum_eq_trace {H : Type*} [Group H] {d : ℕ}
    (U : UnitaryMatrixRep H d) (g h : H) :
    (∑ r : Fin d, ∑ s : Fin d, star (U.ρ g r s) * U.ρ (g * h) r s) = Matrix.trace (U.ρ h) := by
  have hAdj : (U.ρ g)ᴴ * U.ρ g = 1 := by
    have h1 : (U.ρ g)ᴴ = U.ρ g⁻¹ := by
      calc (U.ρ g)ᴴ = 1 * (U.ρ g)ᴴ := (Matrix.one_mul _).symm
        _ = (U.ρ g⁻¹ * U.ρ g) * (U.ρ g)ᴴ := by rw [← map_mul, inv_mul_cancel, map_one]
        _ = U.ρ g⁻¹ * (U.ρ g * (U.ρ g)ᴴ) := Matrix.mul_assoc _ _ _
        _ = U.ρ g⁻¹ * 1 := by rw [U.hUnitary g]
        _ = U.ρ g⁻¹ := Matrix.mul_one _
    rw [h1, ← map_mul, inv_mul_cancel, map_one]
  have hProd : (U.ρ g)ᴴ * U.ρ (g * h) = U.ρ h := by
    rw [map_mul, ← Matrix.mul_assoc, hAdj, Matrix.one_mul]
  rw [← hProd, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

private lemma prefixRetainedDensity_sub_zero (T η a t : ℝ) :
    prefixRetainedDensity T η a t - prefixRetainedDensity T η 0 t =
      (η / 2) * Real.exp (-t / 2) * a := by
  unfold prefixRetainedDensity
  have hexp : Real.exp (-T / 2) * Real.exp (-(t - T) / 2) = Real.exp (-t / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (4 * Real.exp (-T / 2)) * (Real.exp (-(t - T) / 2) / 2) * (1 / 2 + η / 4 * a) -
        (4 * Real.exp (-T / 2)) * (Real.exp (-(t - T) / 2) / 2) * (1 / 2 + η / 4 * 0)
      = (η / 2) * (Real.exp (-T / 2) * Real.exp (-(t - T) / 2)) * a := by ring
    _ = (η / 2) * Real.exp (-t / 2) * a := by rw [hexp]

private lemma entrySignal_pair_sum {H : Type*} [Group H] {d : ℕ}
    (U : UnitaryMatrixRep H d) (r s : Fin d) (α t l : ℝ) (g h' : H) :
    entrySignal U r s false α t g * entrySignal U r s false α (t + l) (g * h') +
    entrySignal U r s true α t g * entrySignal U r s true α (t + l) (g * h') =
      (star (U.ρ g r s) * U.ρ (g * h') r s *
        Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))).re := by
  let z₁ : ℂ := Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ)) * U.ρ g r s
  let z₂ : ℂ := Complex.exp (-((α : ℂ) * Complex.I) * ((t + l : ℝ) : ℂ)) * U.ρ (g * h') r s
  have h1 : entrySignal U r s false α t g * entrySignal U r s false α (t + l) (g * h') +
      entrySignal U r s true α t g * entrySignal U r s true α (t + l) (g * h') =
      (star z₁ * z₂).re := by
    change z₁.re * z₂.re + z₁.im * z₂.im = (star z₁ * z₂).re
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [h1]
  have hstarExp :
      star (Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))) =
        Complex.exp (((α : ℂ) * Complex.I) * (t : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hmul : star z₁ * z₂ =
      star (U.ρ g r s) * U.ρ (g * h') r s * Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ)) := by
    simp only [z₁, z₂, star_mul, hstarExp]
    have hexp :
        Complex.exp (((α : ℂ) * Complex.I) * (t : ℂ)) *
          Complex.exp (-((α : ℂ) * Complex.I) * ((t + l : ℝ) : ℂ)) =
        Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc star (U.ρ g r s) * Complex.exp (((α : ℂ) * Complex.I) * (t : ℂ)) *
          (Complex.exp (-((α : ℂ) * Complex.I) * ((t + l : ℝ) : ℂ)) * U.ρ (g * h') r s)
        = star (U.ρ g r s) * U.ρ (g * h') r s *
            (Complex.exp (((α : ℂ) * Complex.I) * (t : ℂ)) *
              Complex.exp (-((α : ℂ) * Complex.I) * ((t + l : ℝ) : ℂ))) := by ring
      _ = star (U.ρ g r s) * U.ρ (g * h') r s *
            Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ)) := by rw [hexp]
  rw [hmul]

private lemma entrySignal_continuous {H : Type*} [Group H] {d : ℕ}
    (U : UnitaryMatrixRep H d) (r s : Fin d) (σ : Bool) (α : ℝ) (g : H) :
    Continuous (fun t : ℝ => entrySignal U r s σ α t g) := by
  have hz : Continuous (fun t : ℝ =>
      Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ)) * U.ρ g r s) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      continuous_const
  cases σ
  · exact Complex.continuous_re.comp hz
  · exact Complex.continuous_im.comp hz

private lemma expectationSpace_isInt_sum {ι : Type*} [DecidableEq ι]
    (E : ExpectationSpace) (s : Finset ι) (f : ι → E.Ω → ℝ)
    (hf : ∀ i ∈ s, E.isInt (f i)) :
    E.isInt (fun ω => ∑ i ∈ s, f i ω) := by
  induction s using Finset.induction with
  | empty => simpa using E.hIntConst 0
  | @insert a t ha ih =>
    have h1 : (fun ω => ∑ i ∈ insert a t, f i ω) = fun ω => f a ω + ∑ i ∈ t, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [h1]
    exact E.hIntAdd _ _ (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma expectationSpace_expect_sum {ι : Type*} [DecidableEq ι]
    (E : ExpectationSpace) (s : Finset ι) (f : ι → E.Ω → ℝ)
    (hf : ∀ i ∈ s, E.isInt (f i)) :
    E.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, E.expect (f i) := by
  induction s using Finset.induction with
  | empty => simpa using E.hExpectConst 0
  | @insert a t ha ih =>
    have h1 : (fun ω => ∑ i ∈ insert a t, f i ω) = fun ω => f a ω + ∑ i ∈ t, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha, E.hExpectAdd _ _ (hf a (Finset.mem_insert_self a t))
      (expectationSpace_isInt_sum E t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem theorem_2_2_many_interval_profile_application (M : ManyIntervalProfileContext) :
    (∃ C_U : ℝ, 0 ≤ C_U ∧ ∀ α : ℝ, ∀ X : ℝ, 1 ≤ X →
      (M.fejerRamp α X).re ≤ C_U * X * Real.log (2 + |α|)) ∧
    M.primePowSum =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) ∧
    M.primeSum =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) ∧
    (∀ K : Set ℂ, K ⊆ HalfPlaneGt ((1 : ℝ) / 2) → IsCompact K →
      TendstoUniformlyOn M.logEulerPartial M.logEulerLimit atTop K) ∧
    DifferentiableOn ℂ M.logEulerLimit (HalfPlaneGt ((1 : ℝ) / 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heps : 0 < M.eta / 2 := half_pos M.hEtaPos
  have heps2 : 0 < (M.eta / 2) ^ 2 := sq_pos_of_pos heps
  have hFejer : ∃ C_U : ℝ, 0 ≤ C_U ∧ ∀ α : ℝ, ∀ X : ℝ, 1 ≤ X →
      (M.fejerRamp α X).re ≤ C_U * X * Real.log (2 + |α|) := by
    let C_band : ℝ := 1 / M.bandLen + 1
    let C_perEntry : ℝ :=
      (M.C_scalar + C_band * (M.C_m * M.C_M + M.C_base)) / Real.log 2 + C_band * M.C_slot
    let C_U : ℝ := (2 * (M.d : ℝ) ^ 2 * C_perEntry) / (M.eta / 2) ^ 2
    have hCband_nn : 0 ≤ C_band := by positivity [M.hBandLenPos]
    have hCper_nn : 0 ≤ C_perEntry := by
      refine add_nonneg (div_nonneg (add_nonneg M.hScalarNonneg
        (mul_nonneg hCband_nn (add_nonneg (mul_nonneg M.hCmNonneg M.hCMNonneg) M.hBaseNonneg)))
        hlog2.le) (mul_nonneg hCband_nn M.hSlotNonneg)
    have hCU_nn : 0 ≤ C_U := by positivity [hCper_nn, heps2]
    refine ⟨C_U, hCU_nn, fun α X hX => ?_⟩
    have hX0 : 0 ≤ X := by linarith
    have hlogα : Real.log 2 ≤ Real.log (2 + |α|) := log_two_le_log_two_add_abs α
    let N : ℕ := ⌊X / M.bandLen⌋₊ + 1
    let E := M.probSpace α X
    have hN_le : (N : ℝ) ≤ C_band * X := by
      have hfl : (⌊X / M.bandLen⌋₊ : ℝ) ≤ X / M.bandLen :=
        Nat.floor_le (div_nonneg hX0 M.hBandLenPos.le)
      have h1 : (N : ℝ) = (⌊X / M.bandLen⌋₊ : ℝ) + 1 := by simp [N]
      rw [h1]
      have h2 : X / M.bandLen + 1 ≤ (1 / M.bandLen + 1) * X := by
        have : (1 / M.bandLen + 1) * X = X / M.bandLen + X := by ring
        linarith
      linarith
    -- Step 1: Per-(r, s, σ) expected area upper bound via ExpectationSpace + independence + covariance + submodular split
    have hPerEntryExp : ∀ (r s : Fin M.d) (σ : Bool),
        E.expect (M.outcomeR α X r s σ) ≤
          M.baseMass X * M.baseMoment X +
          (N : ℝ) * (M.C_m * M.C_M + M.C_base + M.C_slot * Real.log (2 + |α|)) := by
      intro r s σ
      let prodFn : E.Ω → ℝ := fun ω =>
        (∑ k : Fin N, M.bandMass α X r s σ k ω) * (∑ k : Fin N, M.bandMoment α X r s σ k ω)
      let cutFn : E.Ω → ℝ := fun ω =>
        ∑ k : Fin N, ∑ j : Fin (M.numCuts α X r s σ k ω),
          M.submod.cost (M.bandProfile α X r s σ k ω ⊓ M.cutSlot α X r s σ k ω j)
      have hProdEq : prodFn = fun ω =>
          ∑ k₁ : Fin N, ∑ k₂ : Fin N, M.bandMass α X r s σ k₁ ω * M.bandMoment α X r s σ k₂ ω := by
        funext ω
        simp only [prodFn, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      have hIntProd : E.isInt prodFn := by
        rw [hProdEq]
        exact expectationSpace_isInt_sum E Finset.univ _ fun k₁ _ =>
          expectationSpace_isInt_sum E Finset.univ _ fun k₂ _ =>
            M.hIntBandProd α X r s σ k₁ k₂ hX
      have hIntCut : E.isInt cutFn :=
        expectationSpace_isInt_sum E Finset.univ _ fun k _ => M.hIntBandCutCost α X r s σ k hX
      have hExpArea : E.expect (M.outcomeR α X r s σ) ≤ E.expect prodFn + E.expect cutFn := by
        rw [← E.hExpectAdd prodFn cutFn hIntProd hIntCut]
        exact E.hExpectMono _ _ (M.hIntOutcomeR α X r s σ hX)
          (E.hIntAdd prodFn cutFn hIntProd hIntCut)
          (fun ω => M.hOutcomeAreaIneq α X r s σ ω hX)
      -- Bound E.expect prodFn via distinct-band independence + same-band covariance ≤ C_m * C_M
      have hMassMom : E.expect prodFn ≤ M.baseMass X * M.baseMoment X + (N : ℝ) * (M.C_m * M.C_M) := by
        rw [hProdEq, expectationSpace_expect_sum E Finset.univ _ (fun k₁ _ =>
          expectationSpace_isInt_sum E Finset.univ _ fun k₂ _ => M.hIntBandProd α X r s σ k₁ k₂ hX)]
        have hinner : ∀ k₁ : Fin N,
            E.expect (fun ω => ∑ k₂ : Fin N, M.bandMass α X r s σ k₁ ω * M.bandMoment α X r s σ k₂ ω) =
            ∑ k₂ : Fin N, E.expect (fun ω => M.bandMass α X r s σ k₁ ω * M.bandMoment α X r s σ k₂ ω) :=
          fun k₁ => expectationSpace_expect_sum E Finset.univ _ fun k₂ _ =>
            M.hIntBandProd α X r s σ k₁ k₂ hX
        rw [Finset.sum_congr rfl fun k₁ _ => hinner k₁]
        have hbaseProd :
            M.baseMass X * M.baseMoment X =
            ∑ k₁ : Fin N, ∑ k₂ : Fin N,
              E.expect (fun ω => M.bandMass α X r s σ k₁ ω) *
                E.expect (fun ω => M.bandMoment α X r s σ k₂ ω) := by
          rw [← M.hMeanMassEq M.hNoInv α X r s σ hX, ← M.hMeanMomentEq M.hNoInv α X r s σ hX,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ => Finset.mul_sum _ _ _
        have hdiagSum : (N : ℝ) * (M.C_m * M.C_M) =
            ∑ k₁ : Fin N, ∑ k₂ : Fin N, if k₁ = k₂ then M.C_m * M.C_M else 0 := by
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [hbaseProd, hdiagSum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k₂ _ => ?_
        by_cases hkk : k₁ = k₂
        · subst hkk
          simp only [↓reduceIte]
          have hprod_le : ∀ ω : E.Ω,
              M.bandMass α X r s σ k₁ ω * M.bandMoment α X r s σ k₁ ω ≤ M.C_m * M.C_M := by
            intro ω
            have h1 := M.hBandMassBound α X r s σ k₁ ω hX
            have h2 := M.hBandMomentBound α X r s σ k₁ ω hX
            have h3 := mul_le_mul h1 h2 (M.hBandMomentNonneg α X r s σ k₁ ω)
              (mul_nonneg M.hCmNonneg (Real.exp_pos _).le)
            have hexp1 : Real.exp (-((k₁ : ℝ) * M.bandLen) / 2) *
                Real.exp (((k₁ : ℝ) * M.bandLen) / 2) = 1 := by
              rw [← Real.exp_add]
              have h0 : -((k₁ : ℝ) * M.bandLen) / 2 + ((k₁ : ℝ) * M.bandLen) / 2 = 0 := by ring
              rw [h0, Real.exp_zero]
            calc M.bandMass α X r s σ k₁ ω * M.bandMoment α X r s σ k₁ ω
                ≤ (M.C_m * Real.exp (-((k₁ : ℝ) * M.bandLen) / 2)) *
                    (M.C_M * Real.exp (((k₁ : ℝ) * M.bandLen) / 2)) := h3
              _ = M.C_m * M.C_M * (Real.exp (-((k₁ : ℝ) * M.bandLen) / 2) *
                    Real.exp (((k₁ : ℝ) * M.bandLen) / 2)) := by ring
              _ = M.C_m * M.C_M := by rw [hexp1, mul_one]
          have hE_le : E.expect (fun ω => M.bandMass α X r s σ k₁ ω * M.bandMoment α X r s σ k₁ ω) ≤
              M.C_m * M.C_M := by
            rw [← E.hExpectConst (M.C_m * M.C_M)]
            exact E.hExpectMono _ _ (M.hIntBandProd α X r s σ k₁ k₁ hX) (E.hIntConst _) hprod_le
          have hMassNN : 0 ≤ E.expect (fun ω => M.bandMass α X r s σ k₁ ω) := by
            rw [← E.hExpectConst 0]
            exact E.hExpectMono _ _ (E.hIntConst 0) (M.hIntBandMass α X r s σ k₁ hX)
              (fun ω => M.hBandMassNonneg α X r s σ k₁ ω)
          have hMomNN : 0 ≤ E.expect (fun ω => M.bandMoment α X r s σ k₁ ω) := by
            rw [← E.hExpectConst 0]
            exact E.hExpectMono _ _ (E.hIntConst 0) (M.hIntBandMoment α X r s σ k₁ hX)
              (fun ω => M.hBandMomentNonneg α X r s σ k₁ ω)
          linarith [mul_nonneg hMassNN hMomNN]
        · simp only [hkk, ↓reduceIte, add_zero]
          exact (M.hBandIndep α X r s σ k₁ k₂ hX hkk).le
      -- Bound E.expect cutFn via per-outcome submodular split + expected base & slot costs
      have hExpCost : E.expect cutFn ≤ (N : ℝ) * (M.C_base + M.C_slot * Real.log (2 + |α|)) := by
        rw [show cutFn = fun ω => ∑ k : Fin N, ∑ j : Fin (M.numCuts α X r s σ k ω),
              M.submod.cost (M.bandProfile α X r s σ k ω ⊓ M.cutSlot α X r s σ k ω j) from rfl,
          expectationSpace_expect_sum E Finset.univ _ (fun k _ => M.hIntBandCutCost α X r s σ k hX)]
        have hband : ∀ k : Fin N,
            E.expect (fun ω => ∑ j : Fin (M.numCuts α X r s σ k ω),
              M.submod.cost (M.bandProfile α X r s σ k ω ⊓ M.cutSlot α X r s σ k ω j)) ≤
            M.C_base + M.C_slot * Real.log (2 + |α|) := by
          intro k
          have h1 : E.expect (fun ω => ∑ j : Fin (M.numCuts α X r s σ k ω),
                M.submod.cost (M.bandProfile α X r s σ k ω ⊓ M.cutSlot α X r s σ k ω j)) ≤
              E.expect (fun ω => M.submod.cost (M.bandProfile α X r s σ k ω)) +
              E.expect (fun ω => ∑ j : Fin (M.numCuts α X r s σ k ω),
                M.submod.cost (M.cutSlot α X r s σ k ω j)) := by
            rw [← E.hExpectAdd _ _ (M.hIntBandBaseCost α X r s σ k hX)
              (M.hIntBandSlotsCost α X r s σ k hX)]
            exact E.hExpectMono _ _ (M.hIntBandCutCost α X r s σ k hX)
              (E.hIntAdd _ _ (M.hIntBandBaseCost α X r s σ k hX) (M.hIntBandSlotsCost α X r s σ k hX))
              (fun ω => theorem_2_2_submodular_split M.submod (M.bandProfile α X r s σ k ω)
                (M.numCuts α X r s σ k ω) (M.cutSlot α X r s σ k ω) (M.hCutSlotDisj α X r s σ k ω))
          exact le_trans h1
            (add_le_add (M.hBandBaseExpCost α X r s σ k hX) (M.hBandSlotsExpCost α X r s σ k hX))
        calc (∑ k : Fin N, E.expect (fun ω => ∑ j : Fin (M.numCuts α X r s σ k ω),
                M.submod.cost (M.bandProfile α X r s σ k ω ⊓ M.cutSlot α X r s σ k ω j)))
            ≤ ∑ _k : Fin N, (M.C_base + M.C_slot * Real.log (2 + |α|)) :=
              Finset.sum_le_sum fun k _ => hband k
          _ = (N : ℝ) * (M.C_base + M.C_slot * Real.log (2 + |α|)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      linarith
    -- Step 2: Evaluate the 2 d^2 summed quadratic term identically to (eta / 2)^2 * (M.fejerRamp α X).re
    let quadTerm : Fin M.d → Fin M.d → Bool → ℝ := fun r s σ =>
      ∑ p ∈ retainedPrimesLe M.isRetainedPrime ⌊Real.exp X⌋₊,
        ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
          if (j : ℝ) * Real.log (p : ℝ) < X then
            Real.log (p : ℝ) *
              ∑ h ∈ M.supp p, M.prob p h *
                ∫ t in (0 : ℝ)..(X - (j : ℝ) * Real.log (p : ℝ)),
                  Real.exp t *
                    (prefixRetainedDensity (bandStart M.bandLen t) M.eta
                        (entrySignal M.U r s σ α t (M.frameBase p h)) t -
                     prefixRetainedDensity (bandStart M.bandLen t) M.eta 0 t) *
                    (prefixRetainedDensity
                        (bandStart M.bandLen (t + (j : ℝ) * Real.log (p : ℝ))) M.eta
                        (entrySignal M.U r s σ α (t + (j : ℝ) * Real.log (p : ℝ))
                          (M.frameBase p h * h ^ j))
                        (t + (j : ℝ) * Real.log (p : ℝ)) -
                     prefixRetainedDensity
                        (bandStart M.bandLen (t + (j : ℝ) * Real.log (p : ℝ))) M.eta 0
                        (t + (j : ℝ) * Real.log (p : ℝ)))
          else 0
    have hSumQuad :
        (∑ r : Fin M.d, ∑ s : Fin M.d, ∑ σ : Bool, quadTerm r s σ) =
        (M.eta / 2) ^ 2 * (M.fejerRamp α X).re := by
      have hbool : ∀ (r s : Fin M.d),
          (∑ σ : Bool, quadTerm r s σ) = quadTerm r s false + quadTerm r s true := fun r s => by
        rw [Fintype.sum_bool, add_comm]
      simp_rw [hbool]
      have hre_pair : ∀ (r s : Fin M.d),
          quadTerm r s false + quadTerm r s true =
          (M.eta / 2) ^ 2 *
            ∑ p ∈ retainedPrimesLe M.isRetainedPrime ⌊Real.exp X⌋₊,
              ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
                if (j : ℝ) * Real.log (p : ℝ) < X then
                  Real.log (p : ℝ) *
                    ((X - (j : ℝ) * Real.log (p : ℝ)) *
                      Real.exp (-((j : ℝ) * Real.log (p : ℝ)) / 2)) *
                    ∑ h ∈ M.supp p, M.prob p h *
                      (star (M.U.ρ (M.frameBase p h) r s) *
                        M.U.ρ (M.frameBase p h * h ^ j) r s *
                        Complex.exp (-((α : ℂ) * Complex.I) *
                          (((j : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))).re
                else 0 := by
        intro r s
        dsimp only [quadTerm]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        set l : ℝ := (j : ℝ) * Real.log (p : ℝ)
        by_cases hl : l < X
        · simp only [hl, ↓reduceIte]
          rw [← mul_add, ← Finset.sum_add_distrib]
          have hprob :
              (∑ h ∈ M.supp p,
                ((M.prob p h *
                  ∫ t in (0 : ℝ)..(X - l),
                    Real.exp t *
                      (prefixRetainedDensity (bandStart M.bandLen t) M.eta
                          (entrySignal M.U r s false α t (M.frameBase p h)) t -
                       prefixRetainedDensity (bandStart M.bandLen t) M.eta 0 t) *
                      (prefixRetainedDensity (bandStart M.bandLen (t + l)) M.eta
                          (entrySignal M.U r s false α (t + l) (M.frameBase p h * h ^ j)) (t + l) -
                       prefixRetainedDensity (bandStart M.bandLen (t + l)) M.eta 0 (t + l))) +
                 (M.prob p h *
                  ∫ t in (0 : ℝ)..(X - l),
                    Real.exp t *
                      (prefixRetainedDensity (bandStart M.bandLen t) M.eta
                          (entrySignal M.U r s true α t (M.frameBase p h)) t -
                       prefixRetainedDensity (bandStart M.bandLen t) M.eta 0 t) *
                      (prefixRetainedDensity (bandStart M.bandLen (t + l)) M.eta
                          (entrySignal M.U r s true α (t + l) (M.frameBase p h * h ^ j)) (t + l) -
                       prefixRetainedDensity (bandStart M.bandLen (t + l)) M.eta 0 (t + l))))) =
              (M.eta / 2) ^ 2 * ((X - l) * Real.exp (-l / 2)) *
                ∑ h ∈ M.supp p, M.prob p h *
                  (star (M.U.ρ (M.frameBase p h) r s) *
                    M.U.ρ (M.frameBase p h * h ^ j) r s *
                    Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))).re := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [← mul_add]
            have hsimp : ∀ (σ : Bool) (t : ℝ),
                Real.exp t *
                  (prefixRetainedDensity (bandStart M.bandLen t) M.eta
                      (entrySignal M.U r s σ α t (M.frameBase p h)) t -
                   prefixRetainedDensity (bandStart M.bandLen t) M.eta 0 t) *
                  (prefixRetainedDensity (bandStart M.bandLen (t + l)) M.eta
                      (entrySignal M.U r s σ α (t + l) (M.frameBase p h * h ^ j)) (t + l) -
                   prefixRetainedDensity (bandStart M.bandLen (t + l)) M.eta 0 (t + l)) =
                (M.eta / 2) ^ 2 *
                  (Real.exp (-t / 2) * Real.exp (-(t + l) / 2) * Real.exp t) *
                  (entrySignal M.U r s σ α t (M.frameBase p h) *
                   entrySignal M.U r s σ α (t + l) (M.frameBase p h * h ^ j)) := by
              intro σ t
              rw [prefixRetainedDensity_sub_zero, prefixRetainedDensity_sub_zero]
              ring
            simp_rw [hsimp]
            have hint : ∀ σ : Bool,
                IntervalIntegrable
                  (fun t : ℝ => (M.eta / 2) ^ 2 *
                    (Real.exp (-t / 2) * Real.exp (-(t + l) / 2) * Real.exp t) *
                    (entrySignal M.U r s σ α t (M.frameBase p h) *
                     entrySignal M.U r s σ α (t + l) (M.frameBase p h * h ^ j)))
                  volume 0 (X - l) := fun σ => by
              refine Continuous.intervalIntegrable ?_ _ _
              have hc1 : Continuous (fun t : ℝ =>
                  Real.exp (-t / 2) * Real.exp (-(t + l) / 2) * Real.exp t) :=
                ((Real.continuous_exp.comp (continuous_neg.div_const 2)).mul
                  (Real.continuous_exp.comp ((continuous_id.add continuous_const).neg.div_const 2))).mul
                  Real.continuous_exp
              have hc2 : Continuous (fun t : ℝ =>
                  entrySignal M.U r s σ α t (M.frameBase p h) *
                  entrySignal M.U r s σ α (t + l) (M.frameBase p h * h ^ j)) :=
                (entrySignal_continuous M.U r s σ α (M.frameBase p h)).mul
                  ((entrySignal_continuous M.U r s σ α (M.frameBase p h * h ^ j)).comp
                    (continuous_id.add continuous_const))
              exact (continuous_const.mul hc1).mul hc2
            rw [← intervalIntegral.integral_add (hint false) (hint true)]
            have hcomb : ∀ t : ℝ,
                (M.eta / 2) ^ 2 * (Real.exp (-t / 2) * Real.exp (-(t + l) / 2) * Real.exp t) *
                  (entrySignal M.U r s false α t (M.frameBase p h) *
                   entrySignal M.U r s false α (t + l) (M.frameBase p h * h ^ j)) +
                (M.eta / 2) ^ 2 * (Real.exp (-t / 2) * Real.exp (-(t + l) / 2) * Real.exp t) *
                  (entrySignal M.U r s true α t (M.frameBase p h) *
                   entrySignal M.U r s true α (t + l) (M.frameBase p h * h ^ j)) =
                (Real.exp (-t / 2) * Real.exp (-(t + l) / 2) * Real.exp t) *
                  ((M.eta / 2) ^ 2 *
                    (star (M.U.ρ (M.frameBase p h) r s) *
                      M.U.ρ (M.frameBase p h * h ^ j) r s *
                      Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))).re) := by
              intro t
              rw [← mul_add, entrySignal_pair_sum]
              ring
            simp_rw [hcomb]
            rw [intervalIntegral.integral_mul_const,
              (theorem_2_2_unitary_correlation M.U 1 1 X l hl.le).2]
            ring
          rw [hprob]
          ring
        · simp [hl]
      simp_rw [hre_pair]
      have hpull :
          (∑ r : Fin M.d, ∑ s : Fin M.d,
            (M.eta / 2) ^ 2 *
              ∑ p ∈ retainedPrimesLe M.isRetainedPrime ⌊Real.exp X⌋₊,
                ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
                  if (j : ℝ) * Real.log (p : ℝ) < X then
                    Real.log (p : ℝ) *
                      ((X - (j : ℝ) * Real.log (p : ℝ)) *
                        Real.exp (-((j : ℝ) * Real.log (p : ℝ)) / 2)) *
                      ∑ h ∈ M.supp p, M.prob p h *
                        (star (M.U.ρ (M.frameBase p h) r s) *
                          M.U.ρ (M.frameBase p h * h ^ j) r s *
                          Complex.exp (-((α : ℂ) * Complex.I) *
                            (((j : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))).re
                  else 0) =
          (M.eta / 2) ^ 2 *
            ∑ r : Fin M.d, ∑ s : Fin M.d,
              ∑ p ∈ retainedPrimesLe M.isRetainedPrime ⌊Real.exp X⌋₊,
                ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
                  if (j : ℝ) * Real.log (p : ℝ) < X then
                    Real.log (p : ℝ) *
                      ((X - (j : ℝ) * Real.log (p : ℝ)) *
                        Real.exp (-((j : ℝ) * Real.log (p : ℝ)) / 2)) *
                      ∑ h ∈ M.supp p, M.prob p h *
                        (star (M.U.ρ (M.frameBase p h) r s) *
                          M.U.ρ (M.frameBase p h * h ^ j) r s *
                          Complex.exp (-((α : ℂ) * Complex.I) *
                            (((j : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))).re
                  else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      rw [hpull]
      congr 1
      unfold ManyIntervalProfileContext.fejerRamp canonicalFejerRamp
      rw [Complex.re_sum]
      rw [Finset.sum_comm]
      have hswap_r : ∀ s : Fin M.d,
          (∑ r : Fin M.d,
            ∑ p ∈ retainedPrimesLe M.isRetainedPrime ⌊Real.exp X⌋₊,
              ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
                if (j : ℝ) * Real.log (p : ℝ) < X then
                  Real.log (p : ℝ) *
                    ((X - (j : ℝ) * Real.log (p : ℝ)) *
                      Real.exp (-((j : ℝ) * Real.log (p : ℝ)) / 2)) *
                    ∑ h ∈ M.supp p, M.prob p h *
                      (star (M.U.ρ (M.frameBase p h) r s) *
                        M.U.ρ (M.frameBase p h * h ^ j) r s *
                        Complex.exp (-((α : ℂ) * Complex.I) *
                          (((j : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))).re
                else 0) =
          ∑ p ∈ retainedPrimesLe M.isRetainedPrime ⌊Real.exp X⌋₊,
            ∑ r : Fin M.d,
              ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
                if (j : ℝ) * Real.log (p : ℝ) < X then
                  Real.log (p : ℝ) *
                    ((X - (j : ℝ) * Real.log (p : ℝ)) *
                      Real.exp (-((j : ℝ) * Real.log (p : ℝ)) / 2)) *
                    ∑ h ∈ M.supp p, M.prob p h *
                      (star (M.U.ρ (M.frameBase p h) r s) *
                        M.U.ρ (M.frameBase p h * h ^ j) r s *
                        Complex.exp (-((α : ℂ) * Complex.I) *
                          (((j : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))).re
                else 0 := fun _ => Finset.sum_comm
      simp_rw [hswap_r]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.re_sum]
      have hswap_j : ∀ s : Fin M.d,
          (∑ r : Fin M.d,
            ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
              if (j : ℝ) * Real.log (p : ℝ) < X then
                Real.log (p : ℝ) *
                  ((X - (j : ℝ) * Real.log (p : ℝ)) *
                    Real.exp (-((j : ℝ) * Real.log (p : ℝ)) / 2)) *
                  ∑ h ∈ M.supp p, M.prob p h *
                    (star (M.U.ρ (M.frameBase p h) r s) *
                      M.U.ρ (M.frameBase p h * h ^ j) r s *
                      Complex.exp (-((α : ℂ) * Complex.I) *
                        (((j : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))).re
              else 0) =
          ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
            ∑ r : Fin M.d,
              if (j : ℝ) * Real.log (p : ℝ) < X then
                Real.log (p : ℝ) *
                  ((X - (j : ℝ) * Real.log (p : ℝ)) *
                    Real.exp (-((j : ℝ) * Real.log (p : ℝ)) / 2)) *
                  ∑ h ∈ M.supp p, M.prob p h *
                    (star (M.U.ρ (M.frameBase p h) r s) *
                      M.U.ρ (M.frameBase p h * h ^ j) r s *
                      Complex.exp (-((α : ℂ) * Complex.I) *
                        (((j : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))).re
              else 0 := fun _ => Finset.sum_comm
      simp_rw [hswap_j]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      set l : ℝ := (j : ℝ) * Real.log (p : ℝ)
      by_cases hl : l < X
      · simp only [hl, ↓reduceIte]
        simp_rw [← Finset.mul_sum]
        have htr :
            (∑ s : Fin M.d, ∑ r : Fin M.d, ∑ h ∈ M.supp p, M.prob p h *
              (star (M.U.ρ (M.frameBase p h) r s) *
                M.U.ρ (M.frameBase p h * h ^ j) r s *
                Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))).re) =
            ∑ h ∈ M.supp p, M.prob p h *
              (Matrix.trace (M.U.ρ (h ^ j)) *
                Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))).re := by
          have hs1 : ∀ s : Fin M.d,
              (∑ r : Fin M.d, ∑ h ∈ M.supp p, M.prob p h *
                (star (M.U.ρ (M.frameBase p h) r s) *
                  M.U.ρ (M.frameBase p h * h ^ j) r s *
                  Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))).re) =
              ∑ h ∈ M.supp p, M.prob p h *
                ∑ r : Fin M.d,
                  (star (M.U.ρ (M.frameBase p h) r s) *
                    M.U.ρ (M.frameBase p h * h ^ j) r s *
                    Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))).re := fun s => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
          simp_rw [hs1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          have h1 :
              (∑ r : Fin M.d, ∑ s : Fin M.d,
                (star (M.U.ρ (M.frameBase p h) r s) *
                  M.U.ρ (M.frameBase p h * h ^ j) r s *
                  Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))).re) =
              ((∑ r : Fin M.d, ∑ s : Fin M.d,
                star (M.U.ρ (M.frameBase p h) r s) *
                  M.U.ρ (M.frameBase p h * h ^ j) r s) *
                Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))).re := by
            rw [Finset.sum_mul, Complex.re_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul, Complex.re_sum]
          rw [h1, unitary_frame_entry_sum_eq_trace M.U (M.frameBase p h) (h ^ j)]
        rw [htr]
        have hExpSplit :
            Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (l : ℂ)) =
            ((Real.exp (-l / 2) : ℝ) : ℂ) * Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ)) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hExpSplit]
        have hProbSum :
            (((X - l) * Real.log (p : ℝ) : ℝ) : ℂ) *
              M.b p j *
              (((Real.exp (-l / 2) : ℝ) : ℂ) *
                Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))) =
            ((Real.log (p : ℝ) * ((X - l) * Real.exp (-l / 2)) : ℝ) : ℂ) *
              ∑ h ∈ M.supp p,
                (M.prob p h : ℂ) * (Matrix.trace (M.U.ρ (h ^ j)) *
                  Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))) := by
          unfold ManyIntervalProfileContext.b
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          push_cast; ring
        rw [hProbSum, Complex.re_ofReal_mul, Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun h _ => (Complex.re_ofReal_mul _ _).symm
      · simp [hl]
    -- Step 3: Combine hPerEntryExp summed over 2 d^2 entries with hSumOutcomeExpectExpand + hLinZero + hScalarRect
    have hPerEntryBound :
        M.baseMass X * M.baseMoment X - M.baseR0 X +
          (N : ℝ) * (M.C_m * M.C_M + M.C_base + M.C_slot * Real.log (2 + |α|)) ≤
        C_perEntry * X * Real.log (2 + |α|) := by
      have hRect := M.hScalarRect X hX
      have hA_nn : 0 ≤ M.C_m * M.C_M + M.C_base :=
        add_nonneg (mul_nonneg M.hCmNonneg M.hCMNonneg) M.hBaseNonneg
      have hS_nn : 0 ≤ M.C_scalar + C_band * (M.C_m * M.C_M + M.C_base) :=
        add_nonneg M.hScalarNonneg (mul_nonneg hCband_nn hA_nn)
      have hLinPart :
          M.C_scalar * X + (N : ℝ) * (M.C_m * M.C_M + M.C_base) ≤
          ((M.C_scalar + C_band * (M.C_m * M.C_M + M.C_base)) / Real.log 2) *
            X * Real.log (2 + |α|) := by
        have h1 : M.C_scalar * X + (N : ℝ) * (M.C_m * M.C_M + M.C_base) ≤
            (M.C_scalar + C_band * (M.C_m * M.C_M + M.C_base)) * X := by
          have := mul_le_mul_of_nonneg_right hN_le hA_nn
          linarith
        have h2 : 1 ≤ Real.log (2 + |α|) / Real.log 2 := (one_le_div hlog2).mpr hlogα
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hS_nn hX0)
        calc M.C_scalar * X + (N : ℝ) * (M.C_m * M.C_M + M.C_base)
            ≤ (M.C_scalar + C_band * (M.C_m * M.C_M + M.C_base)) * X * 1 := by linarith
          _ ≤ (M.C_scalar + C_band * (M.C_m * M.C_M + M.C_base)) * X *
                (Real.log (2 + |α|) / Real.log 2) := h3
          _ = ((M.C_scalar + C_band * (M.C_m * M.C_M + M.C_base)) / Real.log 2) *
                X * Real.log (2 + |α|) := by ring
      have hLogPart :
          (N : ℝ) * (M.C_slot * Real.log (2 + |α|)) ≤
          (C_band * M.C_slot) * X * Real.log (2 + |α|) := by
        have hlog_nn : 0 ≤ M.C_slot * Real.log (2 + |α|) :=
          mul_nonneg M.hSlotNonneg (le_trans hlog2.le hlogα)
        have := mul_le_mul_of_nonneg_right hN_le hlog_nn
        linarith
      have hsplit : (N : ℝ) * (M.C_m * M.C_M + M.C_base + M.C_slot * Real.log (2 + |α|)) =
          (N : ℝ) * (M.C_m * M.C_M + M.C_base) + (N : ℝ) * (M.C_slot * Real.log (2 + |α|)) := by
        ring
      have hCeq : ((M.C_scalar + C_band * (M.C_m * M.C_M + M.C_base)) / Real.log 2) *
            X * Real.log (2 + |α|) + (C_band * M.C_slot) * X * Real.log (2 + |α|) =
          C_perEntry * X * Real.log (2 + |α|) := by
        simp only [C_perEntry]; ring
      linarith
    have hLinSumZero :
        (∑ r : Fin M.d, ∑ s : Fin M.d, ∑ σ : Bool, M.profileLin α X r s σ) = 0 := by
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
        Finset.sum_eq_zero fun σ _ => M.hLinZero M.hNoInv α X r s σ hX
    have hSumExp := M.hSumOutcomeExpectExpand α X hX
    rw [hLinSumZero, mul_zero, add_zero] at hSumExp
    have hSumLe :
        (2 * (M.d : ℝ) ^ 2) * M.baseR0 X + (M.eta / 2) ^ 2 * (M.fejerRamp α X).re ≤
        (2 * (M.d : ℝ) ^ 2) *
          (M.baseMass X * M.baseMoment X +
            (N : ℝ) * (M.C_m * M.C_M + M.C_base + M.C_slot * Real.log (2 + |α|))) := by
      rw [← hSumQuad, ← hSumExp]
      calc (∑ r : Fin M.d, ∑ s : Fin M.d, ∑ σ : Bool, E.expect (M.outcomeR α X r s σ))
          ≤ ∑ _r : Fin M.d, ∑ _s : Fin M.d, ∑ _σ : Bool,
              (M.baseMass X * M.baseMoment X +
                (N : ℝ) * (M.C_m * M.C_M + M.C_base + M.C_slot * Real.log (2 + |α|))) :=
            Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun σ _ =>
              hPerEntryExp r s σ
        _ = (2 * (M.d : ℝ) ^ 2) *
              (M.baseMass X * M.baseMoment X +
                (N : ℝ) * (M.C_m * M.C_M + M.C_base + M.C_slot * Real.log (2 + |α|))) := by
            simp only [Finset.sum_const, Fintype.card_bool, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            ring
    have hBoundSum :
        (M.eta / 2) ^ 2 * (M.fejerRamp α X).re ≤
        (2 * (M.d : ℝ) ^ 2 * C_perEntry) * X * Real.log (2 + |α|) := by
      have h2d2_nn : 0 ≤ (2 * (M.d : ℝ) ^ 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hPerEntryBound h2d2_nn
      linarith
    have hDiv := (le_div_iff₀' heps2).mpr hBoundSum
    have hEqR : (2 * (M.d : ℝ) ^ 2 * C_perEntry) * X * Real.log (2 + |α|) / (M.eta / 2) ^ 2 =
        C_U * X * Real.log (2 + |α|) := by
      simp only [C_U]; ring
    rwa [hEqR] at hDiv
  -- Step 4: Derive the remaining 4 conclusions of Theorem 2.2
  have hPow : M.primePowSum =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) :=
    M.hFourierExtract hFejer
  have hHigher : canonicalHigherPowSum M.isRetainedPrime M.b =O[atTop]
      (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) :=
    M.hChebyshevHigher.trans sqrt_isBigO_sqrt_log_sq
  have hLogEq : canonicalPrimeLogSum M.isRetainedPrime M.b =
      fun x => M.primePowSum x - canonicalHigherPowSum M.isRetainedPrime M.b x := by
    funext x
    exact eq_sub_of_add_eq (canonicalPrimePowSum_eq_add M.isRetainedPrime M.b x).symm
  have hLogSum : canonicalPrimeLogSum M.isRetainedPrime M.b =O[atTop]
      (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) := by
    rw [hLogEq]
    exact hPow.sub hHigher
  have hRest := M.hPartialSummation hLogSum
  exact ⟨hFejer, hPow, hRest.1, hRest.2.1, hRest.2.2⟩

/-! ### Rev 10 Application: Finite-Index Induced Orbit Trace & Orthogonal Complement (Corollary 2.3) -/

private lemma iterate_smul_coset {G : Type*} [Group G] {GD : Subgroup G}
    (h_p : G) (n : ℕ) (q : G ⧸ GD) :
    (fun x : G ⧸ GD => h_p • x)^[n] q = h_p ^ n • q := by
  induction n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]

private lemma coset_resDeg_pos {G : Type*} [Group G]
    {GD : Subgroup G} [Finite (G ⧸ GD)] [DecidablePred (· ∈ GD)] {h_p : G}
    (P : CosetOrbitPartition G GD h_p) (y : G ⧸ GD) :
    0 < P.resDeg y := by
  let step : (G ⧸ GD) → (G ⧸ GD) := fun q => h_p • q
  have hbij : Function.Bijective step := (MulAction.toPerm h_p).bijective
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => step^[n] y)
  have hex : ∃ n > 0, step^[n] y = y := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨b - a, by omega, ?_⟩
      have h1 : step^[a] (step^[b - a] y) = step^[a] y := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq.symm]
      exact (hbij.1.iterate a) h1
    · refine ⟨a - b, by omega, ?_⟩
      have h1 : step^[b] (step^[a - b] y) = step^[b] y := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, heq]
      exact (hbij.1.iterate b) h1
  exact Function.minimalPeriod_pos_of_mem_periodicPts hex

private lemma coset_conj_mem_iff_fix {G : Type*} [Group G] (GD : Subgroup G)
    (x : G) (q : G ⧸ GD) :
    (Quotient.out q)⁻¹ * x * Quotient.out q ∈ GD ↔ x • q = q := by
  constructor
  · intro hmem
    have hinv : (Quotient.out q)⁻¹ * (x⁻¹ * Quotient.out q) ∈ GD := by
      have h1 := GD.inv_mem hmem
      simpa [mul_assoc] using h1
    have hmk := QuotientGroup.eq.mpr hinv
    have h1 : x⁻¹ • q = q := by
      have hq : (QuotientGroup.mk (Quotient.out q) : G ⧸ GD) = q := Quotient.out_eq q
      change (QuotientGroup.mk (Quotient.out q) : G ⧸ GD) =
        x⁻¹ • (QuotientGroup.mk (Quotient.out q) : G ⧸ GD) at hmk
      rw [hq] at hmk
      exact hmk.symm
    have := congrArg (x • ·) h1
    simpa [smul_inv_smul] using this.symm
  · intro hfix
    have hmk : (QuotientGroup.mk (x * Quotient.out q) : G ⧸ GD) =
        QuotientGroup.mk (Quotient.out q) := by
      have hq : (QuotientGroup.mk (Quotient.out q) : G ⧸ GD) = q := Quotient.out_eq q
      calc (QuotientGroup.mk (x * Quotient.out q) : G ⧸ GD)
          = x • (QuotientGroup.mk (Quotient.out q) : G ⧸ GD) := rfl
        _ = x • q := by rw [hq]
        _ = q := hfix
        _ = QuotientGroup.mk (Quotient.out q) := hq.symm
    have heq := QuotientGroup.eq.mp hmk
    have hinv := GD.inv_mem heq
    simpa [mul_assoc] using hinv

private lemma matrix_trace_rho_conj {H : Type*} [Group H] {d : ℕ}
    (W : UnitaryMatrixRep H d) (h u : H) :
    Matrix.trace (W.ρ (h⁻¹ * u * h)) = Matrix.trace (W.ρ u) := by
  rw [W.ρ.map_mul, W.ρ.map_mul, Matrix.trace_mul_cycle, ← W.ρ.map_mul, ← W.ρ.map_mul]
  simp

theorem corollary_2_3_induced_orbit_trace_application
    {G : Type*} [Group G] (GD : Subgroup G) [Finite (G ⧸ GD)] [DecidablePred (· ∈ GD)]
    {d : ℕ} (W : UnitaryMatrixRep GD d) (h_p : G)
    (P : CosetOrbitPartition G GD h_p) :
    (∀ a : ℕ, 1 ≤ a →
      inducedFrobTrace GD W h_p a =
        ∑ y ∈ P.reps,
          if P.resDeg y ∣ a then
            (P.resDeg y : ℂ) * Matrix.trace (W.ρ (P.frobReturn y ^ (a / P.resDeg y)))
          else 0) ∧
    (∀ (p f a : ℕ) (s : ℂ), 2 ≤ p → 1 ≤ f → 1 ≤ a → f ∣ a →
      (f : ℝ) * Real.log (p : ℝ) = Real.log (((p ^ f : ℕ) : ℝ)) ∧
      ((f : ℂ) / (a : ℂ)) * (((p : ℂ) ^ a) ^ (-s)) =
        (1 / ((a / f : ℕ) : ℂ)) * ((((p ^ f : ℕ) : ℂ) ^ (a / f)) ^ (-s))) ∧
    IsCompl W.fixedSubspace W.fixedOrthComplement ∧
    (∀ v ∈ W.fixedOrthComplement, (∀ g : GD, W.ρ g *ᵥ v = v) → v = 0) ∧
    (∀ g : GD,
      LinearMap.trace ℂ W.fixedOrthComplement (W.fixedOrthMap g) =
        Matrix.trace (W.ρ g) - (Module.finrank ℂ W.fixedSubspace : ℂ)) := by
  classical
  -- Part 1: Frobenius-induced orbit trace formula
  have hPart1 : ∀ a : ℕ, 1 ≤ a →
      inducedFrobTrace GD W h_p a =
        ∑ y ∈ P.reps,
          if P.resDeg y ∣ a then
            (P.resDeg y : ℂ) * Matrix.trace (W.ρ (P.frobReturn y ^ (a / P.resDeg y)))
          else 0 := by
    intro a _
    let : Fintype (G ⧸ GD) := Fintype.ofFinite _
    let orb : (G ⧸ GD) → Finset (G ⧸ GD) := fun y =>
      (Finset.range (P.resDeg y)).image (fun r => h_p ^ r • y)
    have hPerFix : ∀ y : G ⧸ GD, h_p ^ (P.resDeg y) • y = y := by
      intro y
      rw [← iterate_smul_coset]
      exact Function.iterate_minimalPeriod
    have hPowMod : ∀ (y : G ⧸ GD) (k : ℕ), h_p ^ k • y = h_p ^ (k % P.resDeg y) • y := by
      intro y k
      have hdiv : P.resDeg y * (k / P.resDeg y) + k % P.resDeg y = k := Nat.div_add_mod k (P.resDeg y)
      have hmul_fix : ∀ m : ℕ, h_p ^ (P.resDeg y * m) • y = y := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm => rw [Nat.mul_succ, pow_add, mul_smul, hPerFix y, ihm]
      conv_lhs => rw [← hdiv, add_comm, pow_add, mul_smul, hmul_fix]
    have hInj : ∀ y : G ⧸ GD,
        Set.InjOn (fun r : ℕ => h_p ^ r • y) (Finset.range (P.resDeg y) : Set ℕ) := by
      intro y r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < P.resDeg y := Finset.mem_range.mp hr₁
      have h2 : r₂ < P.resDeg y := Finset.mem_range.mp hr₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : (fun q : G ⧸ GD => h_p • q)^[r₂ - r₁] y = y := by
          have ha : (fun q : G ⧸ GD => h_p • q)^[r₁] ((fun q => h_p • q)^[r₂ - r₁] y) =
              (fun q : G ⧸ GD => h_p • q)^[r₁] y := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le,
              iterate_smul_coset, iterate_smul_coset]
            exact heq.symm
          exact ((MulAction.toPerm h_p).bijective.1.iterate r₁) ha
        have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd hdiff
        have hle := Nat.le_of_dvd (by omega) hdvd
        have : P.resDeg y ≤ r₂ - r₁ := hle
        omega
      · have hdiff : (fun q : G ⧸ GD => h_p • q)^[r₁ - r₂] y = y := by
          have ha : (fun q : G ⧸ GD => h_p • q)^[r₂] ((fun q => h_p • q)^[r₁ - r₂] y) =
              (fun q : G ⧸ GD => h_p • q)^[r₂] y := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le,
              iterate_smul_coset, iterate_smul_coset]
            exact heq
          exact ((MulAction.toPerm h_p).bijective.1.iterate r₂) ha
        have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd hdiff
        have hle := Nat.le_of_dvd (by omega) hdvd
        have : P.resDeg y ≤ r₁ - r₂ := hle
        omega
    have hOrbCard : ∀ y : G ⧸ GD, (orb y).card = P.resDeg y := by
      intro y
      rw [Finset.card_image_of_injOn (hInj y), Finset.card_range]
    have hDisj : (P.reps : Set (G ⧸ GD)).PairwiseDisjoint orb := by
      intro y₁ hy₁ y₂ hy₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      rcases Finset.mem_image.mp hq₁ with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨r₂, hr₂, heq⟩
      have hpos₂ : 0 < P.resDeg y₂ := coset_resDeg_pos P y₂
      have hr₂_lt : r₂ < P.resDeg y₂ := Finset.mem_range.mp hr₂
      have hstep : h_p ^ (P.resDeg y₂ - r₂ + r₁) • y₁ = y₂ := by
        rw [pow_add, mul_smul, ← heq, ← mul_smul, ← pow_add, Nat.sub_add_cancel hr₂_lt.le,
          hPerFix y₂]
      exact hne (P.hDisj y₁ hy₁ y₂ hy₂ _ hstep)
    have hCover : P.reps.biUnion orb = Finset.univ := by
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      obtain ⟨y, hy, k, hk⟩ := P.hCover q
      refine ⟨y, hy, Finset.mem_image.mpr ⟨k % P.resDeg y,
        Finset.mem_range.mpr (Nat.mod_lt k (coset_resDeg_pos P y)), ?_⟩⟩
      rw [← hPowMod y k, hk]
    unfold inducedFrobTrace
    have hUnivEq : (Finset.univ : Finset (G ⧸ GD)) = P.reps.biUnion orb := hCover.symm
    change (∑ q ∈ (Finset.univ : Finset (G ⧸ GD)),
        if hFix : (Quotient.out q)⁻¹ * h_p ^ a * Quotient.out q ∈ GD then
          Matrix.trace (W.ρ ⟨(Quotient.out q)⁻¹ * h_p ^ a * Quotient.out q, hFix⟩)
        else 0) = _
    rw [hUnivEq, Finset.sum_biUnion hDisj]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hterm : ∀ q ∈ orb y,
        (if hFix : (Quotient.out q)⁻¹ * h_p ^ a * Quotient.out q ∈ GD then
          Matrix.trace (W.ρ ⟨(Quotient.out q)⁻¹ * h_p ^ a * Quotient.out q, hFix⟩)
        else 0) =
        if P.resDeg y ∣ a then
          Matrix.trace (W.ρ (P.frobReturn y ^ (a / P.resDeg y)))
        else 0 := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨r, _, rfl⟩
      have hfix_iff : h_p ^ a • (h_p ^ r • y) = h_p ^ r • y ↔ P.resDeg y ∣ a := by
        have hcomm : h_p ^ a • (h_p ^ r • y) = h_p ^ r • (h_p ^ a • y) := by
          rw [← mul_smul, ← mul_smul, ← pow_add, add_comm, pow_add]
        rw [hcomm]
        constructor
        · intro h
          have h0 : h_p ^ a • y = y := (MulAction.toPerm (h_p ^ r)).injective h
          have hper : Function.IsPeriodicPt (fun x : G ⧸ GD => h_p • x) a y := by
            change (fun x : G ⧸ GD => h_p • x)^[a] y = y
            rwa [iterate_smul_coset]
          exact hper.minimalPeriod_dvd
        · intro hdvd
          rcases hdvd with ⟨m, rfl⟩
          have hm : ∀ n : ℕ, h_p ^ (P.resDeg y * n) • y = y := by
            intro n
            induction n with
            | zero => simp
            | succ n ihn => rw [Nat.mul_succ, pow_add, mul_smul, hPerFix y, ihn]
          rw [hm m]
      have hmem_iff :
          (Quotient.out (h_p ^ r • y))⁻¹ * h_p ^ a * Quotient.out (h_p ^ r • y) ∈ GD ↔
          P.resDeg y ∣ a :=
        (coset_conj_mem_iff_fix GD (h_p ^ a) (h_p ^ r • y)).trans hfix_iff
      by_cases hdvd : P.resDeg y ∣ a
      · have hmem : (Quotient.out (h_p ^ r • y))⁻¹ * h_p ^ a * Quotient.out (h_p ^ r • y) ∈ GD :=
          hmem_iff.mpr hdvd
        simp only [hmem, hdvd, ↓reduceDIte, ↓reduceIte]
        have hcos : (QuotientGroup.mk (h_p ^ r * Quotient.out y) : G ⧸ GD) =
            QuotientGroup.mk (Quotient.out (h_p ^ r • y)) := by
          have hout : (QuotientGroup.mk (Quotient.out (h_p ^ r • y)) : G ⧸ GD) = h_p ^ r • y :=
            QuotientGroup.out_eq' _
          calc (QuotientGroup.mk (h_p ^ r * Quotient.out y) : G ⧸ GD)
              = h_p ^ r • (QuotientGroup.mk (Quotient.out y) : G ⧸ GD) := rfl
            _ = h_p ^ r • y := by rw [QuotientGroup.out_eq' y]
            _ = QuotientGroup.mk (Quotient.out (h_p ^ r • y)) := hout.symm
        have hh_mem : (h_p ^ r * Quotient.out y)⁻¹ * Quotient.out (h_p ^ r • y) ∈ GD :=
          QuotientGroup.eq.mp hcos
        let h : GD := ⟨(h_p ^ r * Quotient.out y)⁻¹ * Quotient.out (h_p ^ r • y), hh_mem⟩
        have hconj_eq :
            (⟨(Quotient.out (h_p ^ r • y))⁻¹ * h_p ^ a * Quotient.out (h_p ^ r • y), hmem⟩ : GD) =
            h⁻¹ * (P.frobReturn y ^ (a / P.resDeg y)) * h := by
          ext
          have hpow_coe : ((P.frobReturn y ^ (a / P.resDeg y) : GD) : G) =
              (Quotient.out y)⁻¹ * h_p ^ a * Quotient.out y := by
            have ha : P.resDeg y * (a / P.resDeg y) = a := Nat.mul_div_cancel' hdvd
            have h1 : ∀ n : ℕ, ((Quotient.out y)⁻¹ * h_p ^ (P.resDeg y) * Quotient.out y) ^ n =
                (Quotient.out y)⁻¹ * h_p ^ (P.resDeg y * n) * Quotient.out y := by
              intro n
              induction n with
              | zero => simp
              | succ n ihn =>
                rw [pow_succ, ihn, Nat.mul_succ, pow_add]; group
            simp only [Subgroup.coe_pow, CosetOrbitPartition.frobReturn]
            rw [h1 (a / P.resDeg y), ha]
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, hpow_coe, h]
          have hcomm_p : h_p ^ r * h_p ^ a = h_p ^ a * h_p ^ r := by
            rw [← pow_add, add_comm, pow_add]
          have hinv : (h_p ^ r)⁻¹ * h_p ^ a * h_p ^ r = h_p ^ a := by
            rw [mul_assoc, ← hcomm_p, ← mul_assoc, inv_mul_cancel, one_mul]
          calc (Quotient.out (h_p ^ r • y))⁻¹ * h_p ^ a * Quotient.out (h_p ^ r • y)
              = (Quotient.out (h_p ^ r • y))⁻¹ * (h_p ^ r * Quotient.out y) *
                  ((Quotient.out y)⁻¹ * ((h_p ^ r)⁻¹ * h_p ^ a * h_p ^ r) * Quotient.out y) *
                  ((h_p ^ r * Quotient.out y)⁻¹ * Quotient.out (h_p ^ r • y)) := by group
            _ = (Quotient.out (h_p ^ r • y))⁻¹ * (h_p ^ r * Quotient.out y) *
                  ((Quotient.out y)⁻¹ * h_p ^ a * Quotient.out y) *
                  ((h_p ^ r * Quotient.out y)⁻¹ * Quotient.out (h_p ^ r • y)) := by rw [hinv]
            _ = ((h_p ^ r * Quotient.out y)⁻¹ * Quotient.out (h_p ^ r • y))⁻¹ *
                  ((Quotient.out y)⁻¹ * h_p ^ a * Quotient.out y) *
                  ((h_p ^ r * Quotient.out y)⁻¹ * Quotient.out (h_p ^ r • y)) := by group
        rw [hconj_eq, matrix_trace_rho_conj]
      · have hnmem : ¬ (Quotient.out (h_p ^ r • y))⁻¹ * h_p ^ a * Quotient.out (h_p ^ r • y) ∈ GD :=
          fun h => hdvd (hmem_iff.mp h)
        simp only [hnmem, hdvd, ↓reduceDIte, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hOrbCard y, nsmul_eq_mul]
    split_ifs <;> simp
  -- Part 2: Log & Euler multiplier conversions
  have hPart2 : ∀ (p f a : ℕ) (s : ℂ), 2 ≤ p → 1 ≤ f → 1 ≤ a → f ∣ a →
      (f : ℝ) * Real.log (p : ℝ) = Real.log (((p ^ f : ℕ) : ℝ)) ∧
      ((f : ℂ) / (a : ℂ)) * (((p : ℂ) ^ a) ^ (-s)) =
        (1 / ((a / f : ℕ) : ℂ)) * ((((p ^ f : ℕ) : ℂ) ^ (a / f)) ^ (-s)) := by
    intro p f a s _ hf ha hdvd
    refine ⟨by rw [Nat.cast_pow, Real.log_pow], ?_⟩
    have hmul : f * (a / f) = a := Nat.mul_div_cancel' hdvd
    have hpow : (((p ^ f : ℕ) : ℂ) ^ (a / f)) = (p : ℂ) ^ a := by
      rw [Nat.cast_pow, ← pow_mul, hmul]
    rw [hpow]
    have hq_pos : 0 < a / f := by
      rcases hdvd with ⟨q, rfl⟩
      rw [Nat.mul_div_cancel_left q (by omega)]
      exact Nat.pos_of_ne_zero (fun h0 => by subst h0; omega)
    have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_ne : ((a / f : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha_eq : (a : ℂ) = (f : ℂ) * ((a / f : ℕ) : ℂ) := by exact_mod_cast hmul.symm
    have hfrac : (f : ℂ) / (a : ℂ) = 1 / ((a / f : ℕ) : ℂ) := by
      rw [ha_eq]
      field_simp [hf_ne, hq_ne]
    rw [hfrac]
  -- Part 3: Orthogonal complement splitting IsCompl W.fixedSubspace W.fixedOrthComplement
  have hDisjSub : Disjoint W.fixedSubspace W.fixedOrthComplement := by
    rw [Submodule.disjoint_def]
    intro v hvF hvO
    have hdot : dotProduct (star v) v = 0 := hvO v hvF
    have hre : (∑ i : Fin d, (star (v i) * v i)).re = 0 := by
      simpa [dotProduct] using congrArg Complex.re hdot
    rw [Complex.re_sum] at hre
    have hsq : ∀ i : Fin d, (star (v i) * v i).re = (v i).re ^ 2 + (v i).im ^ 2 := by
      intro i
      simp [Complex.mul_re, sq]
    simp_rw [hsq] at hre
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      add_nonneg (sq_nonneg (v i).re) (sq_nonneg (v i).im))).mp hre
    funext i
    have hi := hall i (Finset.mem_univ i)
    have hre0 : (v i).re = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    have him0 : (v i).im = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    exact Complex.ext hre0 him0
  have hCompl : IsCompl W.fixedSubspace W.fixedOrthComplement := by
    refine ⟨hDisjSub, ?_⟩
    rw [codisjoint_iff]
    let k := Module.finrank ℂ W.fixedSubspace
    let b := Module.finBasis ℂ W.fixedSubspace
    let ψ : (Fin d → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
      { toFun := fun v i => dotProduct (star (b i).1) v
        map_add' := fun u v => by funext i; exact dotProduct_add _ u v
        map_smul' := fun r v => by
          funext i
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hker : LinearMap.ker ψ = W.fixedOrthComplement := by
      ext v
      simp only [LinearMap.mem_ker]
      constructor
      · intro hv u hu
        have hrepr := (b.sum_repr ⟨u, hu⟩).symm
        have hu_eq : u = ∑ i : Fin k, b.repr ⟨u, hu⟩ i • (b i).1 := by
          have h1 := congrArg Subtype.val hrepr
          simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h1
        rw [hu_eq, star_sum, sum_dotProduct]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [star_smul, smul_dotProduct]
        have hvi : dotProduct (star (b i).1) v = 0 := congrFun hv i
        rw [hvi, smul_zero]
      · intro hv
        funext i
        exact hv (b i).1 (b i).2
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hker, Module.finrank_pi, Fintype.card_fin] at hrn
    have hrange_le : Module.finrank ℂ (LinearMap.range ψ) ≤ k := by
      calc Module.finrank ℂ (LinearMap.range ψ)
          ≤ Module.finrank ℂ (Fin k → ℂ) := Submodule.finrank_le _
        _ = k := by rw [Module.finrank_pi, Fintype.card_fin]
    have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq W.fixedSubspace W.fixedOrthComplement
    rw [hDisjSub.eq_bot, finrank_bot, add_zero] at hsup_eq
    have htop_le : Module.finrank ℂ ↥(W.fixedSubspace ⊔ W.fixedOrthComplement) ≤ d := by
      calc Module.finrank ℂ ↥(W.fixedSubspace ⊔ W.fixedOrthComplement)
          ≤ Module.finrank ℂ (Fin d → ℂ) := Submodule.finrank_le _
        _ = d := by rw [Module.finrank_pi, Fintype.card_fin]
    have hfin_eq : Module.finrank ℂ ↥(W.fixedSubspace ⊔ W.fixedOrthComplement) =
        Module.finrank ℂ (Fin d → ℂ) := by
      rw [Module.finrank_pi, Fintype.card_fin]
      omega
    exact Submodule.eq_top_of_finrank_eq hfin_eq
  -- Part 4: No nonzero fixed vectors in W.fixedOrthComplement
  have hPart4 : ∀ v ∈ W.fixedOrthComplement, (∀ g : GD, W.ρ g *ᵥ v = v) → v = 0 := by
    intro v hvO hvF
    exact (Submodule.disjoint_def.mp hDisjSub) v hvF hvO
  -- Part 5: Trace subtraction formula
  have hPart5 : ∀ g : GD,
      LinearMap.trace ℂ W.fixedOrthComplement (W.fixedOrthMap g) =
        Matrix.trace (W.ρ g) - (Module.finrank ℂ W.fixedSubspace : ℂ) := by
    intro g
    let e : (W.fixedSubspace × W.fixedOrthComplement) ≃ₗ[ℂ] (Fin d → ℂ) :=
      Submodule.prodEquivOfIsCompl W.fixedSubspace W.fixedOrthComplement hCompl
    have hconj : e.conj (LinearMap.prodMap (LinearMap.id : W.fixedSubspace →ₗ[ℂ] W.fixedSubspace)
        (W.fixedOrthMap g)) = Matrix.toLin' (W.ρ g) := by
      apply LinearMap.ext
      intro w
      obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective w
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.id_apply,
        Matrix.toLin'_apply]
      change u.1 + W.ρ g *ᵥ v.1 = W.ρ g *ᵥ (u.1 + v.1)
      rw [Matrix.mulVec_add, u.2 g]
    have htr : Matrix.trace (W.ρ g) =
        (Module.finrank ℂ W.fixedSubspace : ℂ) +
        LinearMap.trace ℂ W.fixedOrthComplement (W.fixedOrthMap g) := by
      rw [← Matrix.trace_toLin'_eq, ← hconj, LinearMap.trace_conj', LinearMap.trace_prodMap',
        LinearMap.trace_id]
    exact eq_sub_of_add_eq' htr.symm
  exact ⟨hPart1, hPart2, hCompl, hPart4, hPart5⟩

end RMSatoTate.Proofs
