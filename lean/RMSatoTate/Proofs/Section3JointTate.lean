-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import RMSatoTate.Defs.Analytic
public import RMSatoTate.Defs.Applications
public import RMSatoTate.Defs.Core
public import RMSatoTate.Proofs.Section2Primes

/-!
# Proofs for Sections 3.3--3.4 (Theorems 3.5 and 3.6)

Proves:
- Finite-group `H^1 = 0` coboundary averaging (`theorem_3_5_cocycle_coboundary`).
- Universal continuous-class-function joint Sato--Tate law on
  ONE fixed compact group, left-invariant `C(K, ℂ)` Haar functional, and sample sequence
  (`theorem_3_5_joint_sato_tate`).
- Continuous pushforward equidistribution along a compact quotient when `C` is nonempty
  (`theorem_3_5_pushforward_forms`; geometric form identification is external).
- Catalan count, `SL_2(ℚ)`-invariance of pairwise alternating 2-tensors, leading-word linear
  independence, and conditional spanning given a dimension upper bound
  (`theorem_3_6_catalan_sl2_invariants`), plus the unconditional dimension bound and exact
  spanning of `sl2TensorInvSubspace m` (`theorem_3_6_sl2_invariants_unconditional`).
- Graded Kunneth-parity + proved noncrossing-pairing spanning + isogeny/Galois descent
  (`theorem_3_6_isogeny_galois_descent`).
- Conditional equality at `u = 1` of minus the meromorphic order, fixed rank, and rational
  cycle rank given `hMatchJ`, `hMatchDim`, and descent inputs (`theorem_3_6_strong_tate`).
-/

public section

open scoped BigOperators
open Filter
open RMSatoTate.Defs

namespace RMSatoTate.Proofs

/-! ### Finite-group H^1 = 0 log-moduli coboundary (Theorem 3.5 companion) -/

theorem theorem_3_5_cocycle_coboundary
    {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℝ V]
    (C : FiniteGroupCocycle G V) :
    ∃ b : V, ∀ g : G, C.c g = b - C.act g b := by
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(Fintype.card G : ℝ)⁻¹ • ∑ h : G, C.c h, fun g => ?_⟩
  have hsum : ∑ h : G, C.c (g * h) = ∑ h : G, C.c h :=
    Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have hexp : ∑ h : G, C.c (g * h) = (Fintype.card G : ℝ) • C.c g + C.act g (∑ h : G, C.c h) := by
    simp_rw [C.hCocycle, Finset.sum_add_distrib, map_sum, Finset.sum_const, Finset.card_univ,
      Nat.cast_smul_eq_nsmul]
  have h1 : (Fintype.card G : ℝ) • C.c g = (∑ h : G, C.c h) - C.act g (∑ h : G, C.c h) := by
    rw [hsum] at hexp
    exact eq_sub_of_add_eq hexp.symm
  have h2 := congrArg (fun x => (Fintype.card G : ℝ)⁻¹ • x) h1
  simp only [smul_smul, inv_mul_cancel₀ hcard_ne, one_smul, smul_sub] at h2
  rw [h2, map_smul]

/-! ### Left-invariant Haar projection formula and universal Theorem 3.5 -/

private theorem tendsto_div_piD_zero_of_isBigO
    (f : ℝ → ℂ) (piD : ℝ → ℝ)
    (hBigO : f =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)))
    (hGrowth : Tendsto (fun x : ℝ => Real.sqrt x * Real.log (2 * x) / piD x) atTop (nhds 0))
    (hPiDPos : ∀ᶠ x in atTop, 0 < piD x) :
    Tendsto (fun x : ℝ => f x / (piD x : ℂ)) atTop (nhds 0) := by
  rcases hBigO.bound with ⟨C, hC⟩
  have hTend : Tendsto (fun x : ℝ => max C 0 * ‖Real.sqrt x * Real.log (2 * x) / piD x‖)
      atTop (nhds 0) := by
    have hnorm : Tendsto (fun x : ℝ => ‖Real.sqrt x * Real.log (2 * x) / piD x‖)
        atTop (nhds 0) := by
      simpa using hGrowth.norm
    simpa using hnorm.const_mul (max C 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hTend
  filter_upwards [hC, hPiDPos] with x hx hpos
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  calc ‖f x‖ / piD x
      ≤ (C * ‖Real.sqrt x * Real.log (2 * x)‖) / piD x :=
        div_le_div_of_nonneg_right hx hpos.le
    _ ≤ (max C 0 * |Real.sqrt x * Real.log (2 * x)|) / piD x := by
        rw [Real.norm_eq_abs]
        gcongr
        exact le_max_left C 0
    _ = max C 0 * (|Real.sqrt x * Real.log (2 * x)| / piD x) := by ring

private def cosetInd (J : JointSatoTateContext) (q : J.Q) : C(J.K, ℂ) :=
  ⟨fun k => if J.projQ k = q then 1 else 0,
    (continuous_of_discreteTopology (f := fun x : J.Q => if x = q then (1 : ℂ) else 0)).comp
      J.hProjCont⟩

private lemma joint_haarK_pullback_eq (J : JointSatoTateContext) (F : J.Q → ℂ) :
    J.haarK ⟨fun k => F (J.projQ k),
      (continuous_of_discreteTopology (f := F)).comp J.hProjCont⟩ =
      ((Fintype.card J.Q : ℂ)⁻¹) * ∑ q : J.Q, F q := by
  have hCosetEq : ∀ q : J.Q, J.haarK (cosetInd J q) = J.haarK (cosetInd J 1) := by
    intro q
    obtain ⟨kg, hkg⟩ := J.hProjSurj q
    have hshift : (⟨fun k => cosetInd J q (kg * k),
        (cosetInd J q).continuous.comp (continuous_const.mul continuous_id)⟩ : C(J.K, ℂ)) =
        cosetInd J 1 := by
      ext k
      simp only [ContinuousMap.coe_mk, cosetInd, map_mul, hkg]
      have hiff : q * J.projQ k = q ↔ J.projQ k = 1 := by
        constructor
        · intro h
          have := congrArg (q⁻¹ * ·) h
          simpa using this
        · intro h; simp [h]
      simp [hiff]
    rw [← J.hHaarLeftInv kg (cosetInd J q), hshift]
  have hSumOne : (∑ q : J.Q, cosetInd J q) = (1 : C(J.K, ℂ)) := by
    ext k
    simp [cosetInd]
  have hOneVal : (Fintype.card J.Q : ℂ) * J.haarK (cosetInd J 1) = 1 := by
    have h1 : J.haarK (∑ q : J.Q, cosetInd J q) = 1 := by
      rw [hSumOne, J.hHaarOne]
    rw [map_sum] at h1
    simp_rw [hCosetEq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact h1
  have hCosetVal : ∀ q : J.Q, J.haarK (cosetInd J q) = (Fintype.card J.Q : ℂ)⁻¹ := by
    intro q
    rw [hCosetEq q]
    exact eq_inv_of_mul_eq_one_right hOneVal
  have hDecomp : (⟨fun k => F (J.projQ k),
      (continuous_of_discreteTopology (f := F)).comp J.hProjCont⟩ : C(J.K, ℂ)) =
      ∑ q : J.Q, F q • cosetInd J q := by
    ext k
    simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, cosetInd]
    simp
  rw [hDecomp, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, smul_eq_mul, hCosetVal q, mul_comm]

private lemma joint_haarK_indicator_eq_muC (J : JointSatoTateContext) :
    J.haarK J.indicatorCont = (J.muC : ℂ) := by
  have h := joint_haarK_pullback_eq J (fun q : J.Q => if q ∈ J.C then (1 : ℂ) else 0)
  have hIndEq : J.indicatorCont =
      ⟨fun k => if J.projQ k ∈ J.C then (1 : ℂ) else 0,
        (continuous_of_discreteTopology (f := fun q : J.Q => if q ∈ J.C then (1 : ℂ) else 0)).comp
          J.hProjCont⟩ := rfl
  rw [hIndEq, h]
  simp only [JointSatoTateContext.muC, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  push_cast
  ring

private lemma joint_muC_expand (J : JointSatoTateContext) :
    (J.muC : ℂ) =
      ∑ i : Fin J.numChars, J.coeff i *
        J.haarK ⟨fun k => J.χ i (J.projQ k),
          (continuous_of_discreteTopology (f := J.χ i)).comp J.hProjCont⟩ := by
  have hIndExp : J.indicatorCont =
      ∑ i : Fin J.numChars, J.coeff i •
        (⟨fun k => J.χ i (J.projQ k),
          (continuous_of_discreteTopology (f := J.χ i)).comp J.hProjCont⟩ : C(J.K, ℂ)) := by
    ext k
    simp only [JointSatoTateContext.indicatorCont, ContinuousMap.coe_mk, ContinuousMap.coe_sum,
      Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact J.hIndicatorExpand (J.projQ k)
  rw [← joint_haarK_indicator_eq_muC J, hIndExp, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

private lemma joint_haarIntegral_expand (J : JointSatoTateContext) (f : C(J.K, ℂ)) :
    J.haarIntegral f =
      ∑ i : Fin J.numChars, J.coeff i *
        J.haarK (⟨fun k => J.χ i (J.projQ k),
          (continuous_of_discreteTopology (f := J.χ i)).comp J.hProjCont⟩ * f) := by
  have hfun : J.indicatorCont * f =
      ∑ i : Fin J.numChars, J.coeff i •
        ((⟨fun k => J.χ i (J.projQ k),
          (continuous_of_discreteTopology (f := J.χ i)).comp J.hProjCont⟩ : C(J.K, ℂ)) * f) := by
    ext k
    simp only [JointSatoTateContext.indicatorCont, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
      ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [J.hIndicatorExpand (J.projQ k), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  unfold JointSatoTateContext.haarIntegral
  rw [hfun, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

private lemma joint_piDC_div_tendsto (J : JointSatoTateContext)
    (hPiDCAsymp : (fun x : ℝ => (J.piDC x : ℂ) - (J.muC : ℂ) * (J.piD x : ℂ)) =O[atTop]
      (fun x : ℝ => Real.sqrt x * Real.log (2 * x))) :
    Tendsto (fun x : ℝ => (J.piDC x : ℂ) / (J.piD x : ℂ)) atTop (nhds (J.muC : ℂ)) := by
  have hDenErr := tendsto_div_piD_zero_of_isBigO
    (fun x => (J.piDC x : ℂ) - (J.muC : ℂ) * (J.piD x : ℂ)) J.piD hPiDCAsymp J.hPiDGrowth J.hPiDPos
  have h1 : Tendsto (fun x : ℝ =>
      (J.muC : ℂ) + ((J.piDC x : ℂ) - (J.muC : ℂ) * (J.piD x : ℂ)) / (J.piD x : ℂ))
      atTop (nhds ((J.muC : ℂ) + 0)) := tendsto_const_nhds.add hDenErr
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [J.hPiDPos] with x hx
  have hne : (J.piD x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  field_simp [hne]
  ring

theorem theorem_3_5_joint_sato_tate (J : JointSatoTateContext) :
    0 ≤ J.muC ∧ J.muC ≤ 1 ∧
    (J.C.Nonempty ↔ 0 < J.muC) ∧
    (J.C = ∅ → ∀ f : C(J.K, ℂ), J.haarIntegral f = 0 ∧ ∀ x : ℝ, J.charSumC f x = 0 ∧ J.piDC x = 0) ∧
    (∀ (s : Finset J.CharIdx) (c : J.CharIdx → ℂ),
      (fun x : ℝ => J.charSumC (∑ j ∈ s, c j • J.charK j) x -
        (J.piD x : ℂ) * J.haarIntegral (∑ j ∈ s, c j • J.charK j))
        =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x))) ∧
    (fun x : ℝ => (J.piDC x : ℂ) - (J.muC : ℂ) * (J.piD x : ℂ)) =O[atTop]
      (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) ∧
    (J.C.Nonempty → ∀ f : C(J.K, ℂ), IsClassFunction f →
      Tendsto (fun x : ℝ => J.charSumC f x / (J.piDC x : ℂ)) atTop
        (nhds (J.haarIntegral f / (J.muC : ℂ)))) := by
  have hQpos : (0 : ℝ) < (Fintype.card J.Q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hMuNN : 0 ≤ J.muC := div_nonneg (Nat.cast_nonneg _) hQpos.le
  have hMuLe1 : J.muC ≤ 1 := by
    unfold JointSatoTateContext.muC
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ J.C)) hQpos.le
  have hNonemptyIff : J.C.Nonempty ↔ 0 < J.muC := by
    unfold JointSatoTateContext.muC
    rw [div_pos_iff_of_pos_right hQpos, Nat.cast_pos, Finset.card_pos]
  have hEmpty : J.C = ∅ → ∀ f : C(J.K, ℂ),
      J.haarIntegral f = 0 ∧ ∀ x : ℝ, J.charSumC f x = 0 ∧ J.piDC x = 0 := by
    intro hC f
    refine ⟨?_, fun x => ?_⟩
    · unfold JointSatoTateContext.haarIntegral
      have h0 : J.indicatorCont * f = 0 := by
        ext k; simp [JointSatoTateContext.indicatorCont, hC]
      rw [h0, map_zero]
    · simp [JointSatoTateContext.charSumC, JointSatoTateContext.piDC, hC]
  -- Quantitative O(√x log(2x)) discrepancy bound (after subtracting the Haar main term) for every supplied continuous class function J.charK j
  have hAllCharO : ∀ j : J.CharIdx,
      (fun x : ℝ => J.charSumC (J.charK j) x - (J.piD x : ℂ) * J.haarIntegral (J.charK j))
        =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) := by
    intro j
    have hSumExp : ∀ x : ℝ,
        J.charSumC (J.charK j) x = ∑ i : Fin J.numChars,
          J.coeff i * ((J.piD x : ℂ) *
            J.haarK (⟨fun k => J.χ i (J.projQ k),
              (continuous_of_discreteTopology (f := J.χ i)).comp J.hProjCont⟩ * J.charK j) +
            (J.charField j i).placePrimeSum ∅ x) := by
      intro x
      have hfilt : J.charSumC (J.charK j) x =
          ∑ v ∈ J.samples x,
            (if J.projQ (J.frobK v) ∈ J.C then (1 : ℂ) else 0) * J.charK j (J.frobK v) := by
        unfold JointSatoTateContext.charSumC
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> simp
      rw [hfilt]
      calc (∑ v ∈ J.samples x,
              (if J.projQ (J.frobK v) ∈ J.C then (1 : ℂ) else 0) * J.charK j (J.frobK v))
          = ∑ v ∈ J.samples x,
              ∑ i : Fin J.numChars, J.coeff i * (J.χ i (J.projQ (J.frobK v)) * J.charK j (J.frobK v)) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [J.hIndicatorExpand (J.projQ (J.frobK v)), Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin J.numChars,
              J.coeff i * ∑ v ∈ J.samples x, J.χ i (J.projQ (J.frobK v)) * J.charK j (J.frobK v) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
        _ = ∑ i : Fin J.numChars,
              J.coeff i * ((J.piD x : ℂ) *
                J.haarK (⟨fun k => J.χ i (J.projQ k),
                  (continuous_of_discreteTopology (f := J.χ i)).comp J.hProjCont⟩ * J.charK j) +
                (J.charField j i).placePrimeSum ∅ x) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [J.hAllCharSum j i x]
            rfl
    have hDiffEq : (fun x : ℝ => J.charSumC (J.charK j) x -
          (J.piD x : ℂ) * J.haarIntegral (J.charK j)) =
        fun x : ℝ => ∑ i : Fin J.numChars, J.coeff i * (J.charField j i).placePrimeSum ∅ x := by
      funext x
      rw [hSumExp x, joint_haarIntegral_expand J (J.charK j), Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hDiffEq]
    have hsum : (∑ i : Fin J.numChars,
        fun x : ℝ => J.coeff i * (J.charField j i).placePrimeSum ∅ x) =O[atTop]
        (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) :=
      Asymptotics.IsBigO.sum fun i _ =>
        ((corollary_2_3_field_estimates (J.charField j i) ∅).2.2.2.2.2.1).const_mul_left (J.coeff i)
    have hfun : (fun x : ℝ => ∑ i : Fin J.numChars, J.coeff i * (J.charField j i).placePrimeSum ∅ x) =
        ∑ i : Fin J.numChars, fun x : ℝ => J.coeff i * (J.charField j i).placePrimeSum ∅ x := by
      funext x
      simp [Finset.sum_apply]
    rw [hfun]
    exact hsum
  -- Prime count piDC asymptotic
  have hPiExp : ∀ x : ℝ,
      (J.piDC x : ℂ) = ∑ i : Fin J.numChars,
        J.coeff i * ((J.piD x : ℂ) *
          J.haarK ⟨fun k => J.χ i (J.projQ k),
            (continuous_of_discreteTopology (f := J.χ i)).comp J.hProjCont⟩ +
          (J.trivField i).placePrimeSum ∅ x) := by
    intro x
    have hfilt : (J.piDC x : ℂ) =
        ∑ v ∈ J.samples x, if J.projQ (J.frobK v) ∈ J.C then (1 : ℂ) else 0 := by
      unfold JointSatoTateContext.piDC
      rw [← Finset.sum_filter]
      simp
    rw [hfilt]
    calc (∑ v ∈ J.samples x, if J.projQ (J.frobK v) ∈ J.C then (1 : ℂ) else 0)
        = ∑ v ∈ J.samples x, ∑ i : Fin J.numChars, J.coeff i * J.χ i (J.projQ (J.frobK v)) := by
          refine Finset.sum_congr rfl fun v _ => J.hIndicatorExpand (J.projQ (J.frobK v))
      _ = ∑ i : Fin J.numChars, J.coeff i * ∑ v ∈ J.samples x, J.χ i (J.projQ (J.frobK v)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
      _ = ∑ i : Fin J.numChars,
            J.coeff i * ((J.piD x : ℂ) *
              J.haarK ⟨fun k => J.χ i (J.projQ k),
                (continuous_of_discreteTopology (f := J.χ i)).comp J.hProjCont⟩ +
              (J.trivField i).placePrimeSum ∅ x) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [J.hTrivFieldSum i x]
          rfl
  have hPiDiffEq : (fun x : ℝ => (J.piDC x : ℂ) - (J.muC : ℂ) * (J.piD x : ℂ)) =
      fun x : ℝ => ∑ i : Fin J.numChars, J.coeff i * (J.trivField i).placePrimeSum ∅ x := by
    funext x
    rw [hPiExp x, joint_muC_expand J, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hPiDCAsymp : (fun x : ℝ => (J.piDC x : ℂ) - (J.muC : ℂ) * (J.piD x : ℂ)) =O[atTop]
      (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) := by
    rw [hPiDiffEq]
    have hsum : (∑ i : Fin J.numChars,
        fun x : ℝ => J.coeff i * (J.trivField i).placePrimeSum ∅ x) =O[atTop]
        (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) :=
      Asymptotics.IsBigO.sum fun i _ =>
        ((corollary_2_3_field_estimates (J.trivField i) ∅).2.2.2.2.2.1).const_mul_left (J.coeff i)
    have hfun : (fun x : ℝ => ∑ i : Fin J.numChars, J.coeff i * (J.trivField i).placePrimeSum ∅ x) =
        ∑ i : Fin J.numChars, fun x : ℝ => J.coeff i * (J.trivField i).placePrimeSum ∅ x := by
      funext x
      simp [Finset.sum_apply]
    rw [hfun]
    exact hsum
  -- Quantitative O(√x log(2x)) discrepancy bound (after subtracting the Haar main term) for every finite linear combination of the continuous class functions J.charK j
  have hCombCharO : ∀ (s : Finset J.CharIdx) (c : J.CharIdx → ℂ),
      (fun x : ℝ => J.charSumC (∑ j ∈ s, c j • J.charK j) x -
        (J.piD x : ℂ) * J.haarIntegral (∑ j ∈ s, c j • J.charK j))
        =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) := by
    intro s c
    have hEq : (fun x : ℝ => J.charSumC (∑ j ∈ s, c j • J.charK j) x -
          (J.piD x : ℂ) * J.haarIntegral (∑ j ∈ s, c j • J.charK j)) =
        ∑ j ∈ s, fun x : ℝ => c j *
          (J.charSumC (J.charK j) x - (J.piD x : ℂ) * J.haarIntegral (J.charK j)) := by
      funext x
      simp only [Finset.sum_apply]
      have hSumLin : J.charSumC (∑ j ∈ s, c j • J.charK j) x =
          ∑ j ∈ s, c j * J.charSumC (J.charK j) x := by
        unfold JointSatoTateContext.charSumC
        have hpt : ∀ v, (∑ j ∈ s, c j • J.charK j) (J.frobK v) =
            ∑ j ∈ s, c j * J.charK j (J.frobK v) := fun v => by simp
        simp_rw [hpt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
      have hIntLin : J.haarIntegral (∑ j ∈ s, c j • J.charK j) =
          ∑ j ∈ s, c j * J.haarIntegral (J.charK j) := by
        unfold JointSatoTateContext.haarIntegral
        have hmul : J.indicatorCont * (∑ j ∈ s, c j • J.charK j) =
            ∑ j ∈ s, c j • (J.indicatorCont * J.charK j) := by
          ext k
          simp only [ContinuousMap.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
            ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hmul, map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
      rw [hSumLin, hIntLin, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hEq]
    exact Asymptotics.IsBigO.sum fun j _ => (hAllCharO j).const_mul_left (c j)
  refine ⟨hMuNN, hMuLe1, hNonemptyIff, hEmpty, hCombCharO, hPiDCAsymp, fun hNe f hf => ?_⟩
  -- Conditional Haar equidistribution for every continuous class function f : C(J.K, ℂ) when J.C is nonempty.
  have hMuPos : 0 < J.muC := hNonemptyIff.mp hNe
  have hMuNe : (J.muC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMuPos.ne'
  have hDen := joint_piDC_div_tendsto J hPiDCAsymp
  -- Step A: Convergence for every single supplied continuous class function J.charK j
  have hCharTend : ∀ j : J.CharIdx,
      Tendsto (fun x : ℝ => J.charSumC (J.charK j) x / (J.piDC x : ℂ)) atTop
        (nhds (J.haarIntegral (J.charK j) / (J.muC : ℂ))) := by
    intro j
    have hNumErr := tendsto_div_piD_zero_of_isBigO
      (fun x => J.charSumC (J.charK j) x - (J.piD x : ℂ) * J.haarIntegral (J.charK j))
      J.piD (hAllCharO j) J.hPiDGrowth J.hPiDPos
    have hNum : Tendsto (fun x : ℝ => J.charSumC (J.charK j) x / (J.piD x : ℂ)) atTop
        (nhds (J.haarIntegral (J.charK j))) := by
      have h1 : Tendsto (fun x : ℝ =>
          J.haarIntegral (J.charK j) +
            (J.charSumC (J.charK j) x - (J.piD x : ℂ) * J.haarIntegral (J.charK j)) /
              (J.piD x : ℂ))
          atTop (nhds (J.haarIntegral (J.charK j) + 0)) := tendsto_const_nhds.add hNumErr
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [J.hPiDPos] with x hx
      have hne : (J.piD x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      field_simp [hne]
      ring
    have hQuot := hNum.div hDen hMuNe
    refine hQuot.congr' ?_
    filter_upwards [J.hPiDPos] with x hx
    have hne : (J.piD x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    exact div_div_div_cancel_right₀ hne (J.charSumC (J.charK j) x) (J.piDC x : ℂ)
  -- Step B: Convergence for every finite linear combination ∑ j ∈ s, c j • J.charK j
  have hLinCombTend : ∀ (s : Finset J.CharIdx) (c : J.CharIdx → ℂ),
      let app : C(J.K, ℂ) := ∑ j ∈ s, c j • J.charK j
      Tendsto (fun x : ℝ => J.charSumC app x / (J.piDC x : ℂ)) atTop
        (nhds (J.haarIntegral app / (J.muC : ℂ))) := by
    intro s c app
    have hSumLin : ∀ x : ℝ,
        J.charSumC app x / (J.piDC x : ℂ) =
          ∑ j ∈ s, c j * (J.charSumC (J.charK j) x / (J.piDC x : ℂ)) := by
      intro x
      unfold JointSatoTateContext.charSumC
      have h1 : (∑ v ∈ (J.samples x).filter (fun v => J.projQ (J.frobK v) ∈ J.C), app (J.frobK v)) =
          ∑ j ∈ s, c j * ∑ v ∈ (J.samples x).filter (fun v => J.projQ (J.frobK v) ∈ J.C),
            J.charK j (J.frobK v) := by
        have hpt : ∀ v, app (J.frobK v) = ∑ j ∈ s, c j * J.charK j (J.frobK v) := by
          intro v; simp [app]
        simp_rw [hpt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
      rw [h1, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hIntLin : J.haarIntegral app / (J.muC : ℂ) =
        ∑ j ∈ s, c j * (J.haarIntegral (J.charK j) / (J.muC : ℂ)) := by
      unfold JointSatoTateContext.haarIntegral
      have hmul : J.indicatorCont * app = ∑ j ∈ s, c j • (J.indicatorCont * J.charK j) := by
        ext k
        simp only [app, ContinuousMap.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
          ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      ring
    simp_rw [hSumLin, hIntLin]
    exact tendsto_finsetSum s fun j _ => (hCharTend j).const_mul (c j)
  -- Step C: Eventual positivity of piDC x and ε/3 approximation from hCharDense + hHaarAbs + hHaarMono
  have hPiDCPos : ∀ᶠ x in atTop, 0 < J.piDC x := by
    have hRe : Tendsto (fun x : ℝ => J.piDC x / J.piD x) atTop (nhds J.muC) := by
      have h0 := (Complex.continuous_re.tendsto _).comp hDen
      refine h0.congr fun x => ?_
      change ((J.piDC x : ℂ) / (J.piD x : ℂ)).re = J.piDC x / J.piD x
      rw [← Complex.ofReal_div, Complex.ofReal_re]
    have hHalf : ∀ᶠ x in atTop, J.muC / 2 < J.piDC x / J.piD x :=
      hRe.eventually (lt_mem_nhds (half_lt_self hMuPos))
    filter_upwards [hHalf, J.hPiDPos] with x hgt hpos
    have hpos' : 0 < J.piD x := hpos
    have hprod : 0 < (J.piDC x / J.piD x) * J.piD x := mul_pos (by linarith) hpos'
    rwa [div_mul_cancel₀ _ hpos'.ne'] at hprod
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / 3 := by linarith
  obtain ⟨s, c, hUnifRaw⟩ := J.hCharDense f hf (ε / 3) hδ
  let app : C(J.K, ℂ) := ∑ j ∈ s, c j • J.charK j
  have hUnif : ∀ k : J.K, ‖f k - app k‖ ≤ ε / 3 := by
    intro k
    simpa [app] using hUnifRaw k
  have hAppTend := hLinCombTend s c
  rw [Metric.tendsto_atTop] at hAppTend
  obtain ⟨N₁, hN₁⟩ := hAppTend (ε / 3) hδ
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hPiDCPos
  refine ⟨max N₁ N₂, fun x hx => ?_⟩
  have hx₁ : N₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx₂ : N₂ ≤ x := le_trans (le_max_right _ _) hx
  have hposC : 0 < J.piDC x := hN₂ x hx₂
  set Fx := (J.samples x).filter (fun v => J.projQ (J.frobK v) ∈ J.C)
  have hcardC : (Fx.card : ℝ) = J.piDC x := rfl
  have hStep1 : ‖J.charSumC f x / (J.piDC x : ℂ) - J.charSumC app x / (J.piDC x : ℂ)‖ ≤ ε / 3 := by
    unfold JointSatoTateContext.charSumC
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hposC.le]
    calc ‖∑ v ∈ Fx, (f (J.frobK v) - app (J.frobK v))‖ / J.piDC x
        ≤ (∑ v ∈ Fx, ‖f (J.frobK v) - app (J.frobK v)‖) / J.piDC x :=
          div_le_div_of_nonneg_right (norm_sum_le _ _) hposC.le
      _ ≤ (∑ _v ∈ Fx, (ε / 3)) / J.piDC x :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => hUnif _) hposC.le
      _ = ((Fx.card : ℝ) * (ε / 3)) / J.piDC x := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ε / 3 := by rw [hcardC, mul_div_cancel_left₀ _ hposC.ne']
  have hStep2 : ‖J.charSumC app x / (J.piDC x : ℂ) - J.haarIntegral app / (J.muC : ℂ)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₁ x hx₁
  have hHaarErr : ‖J.haarIntegral (f - app)‖ ≤ (ε / 3) * J.muC := by
    unfold JointSatoTateContext.haarIntegral
    let diffK : C(J.K, ℂ) := J.indicatorCont * (f - app)
    have h1 := J.hHaarAbs diffK
    have h2 := J.hHaarMono
      ⟨fun k => (‖diffK k‖ : ℂ), Complex.continuous_ofReal.comp diffK.continuous.norm⟩
      (((ε / 3 : ℝ) : ℂ) • J.indicatorCont)
      (fun k => by
        simp only [diffK, ContinuousMap.coe_mk, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
          ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, JointSatoTateContext.indicatorCont,
          Complex.ofReal_re]
        by_cases hk : J.projQ k ∈ J.C
        · simp only [hk, ↓reduceIte, one_mul, mul_one, Complex.ofReal_re]
          exact hUnif k
        · simp [hk])
    have h3 : (J.haarK (((ε / 3 : ℝ) : ℂ) • J.indicatorCont)).re = (ε / 3) * J.muC := by
      rw [map_smul, smul_eq_mul, joint_haarK_indicator_eq_muC J,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith
  have hStep3 : ‖J.haarIntegral app / (J.muC : ℂ) - J.haarIntegral f / (J.muC : ℂ)‖ ≤ ε / 3 := by
    have hlin : J.haarIntegral f - J.haarIntegral app = J.haarIntegral (f - app) := by
      unfold JointSatoTateContext.haarIntegral
      rw [← map_sub]
      congr 1
      ext k
      simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply]
      ring
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hMuPos.le, norm_sub_rev, hlin]
    calc ‖J.haarIntegral (f - app)‖ / J.muC
        ≤ ((ε / 3) * J.muC) / J.muC := div_le_div_of_nonneg_right hHaarErr hMuPos.le
      _ = ε / 3 := mul_div_cancel_right₀ _ hMuPos.ne'
  rw [dist_eq_norm]
  calc ‖J.charSumC f x / (J.piDC x : ℂ) - J.haarIntegral f / (J.muC : ℂ)‖
      = ‖(J.charSumC f x / (J.piDC x : ℂ) - J.charSumC app x / (J.piDC x : ℂ)) +
          ((J.charSumC app x / (J.piDC x : ℂ) - J.haarIntegral app / (J.muC : ℂ)) +
          (J.haarIntegral app / (J.muC : ℂ) - J.haarIntegral f / (J.muC : ℂ)))‖ := by
        congr 1; ring
    _ ≤ ‖J.charSumC f x / (J.piDC x : ℂ) - J.charSumC app x / (J.piDC x : ℂ)‖ +
        ‖(J.charSumC app x / (J.piDC x : ℂ) - J.haarIntegral app / (J.muC : ℂ)) +
          (J.haarIntegral app / (J.muC : ℂ) - J.haarIntegral f / (J.muC : ℂ))‖ :=
      norm_add_le _ _
    _ ≤ ‖J.charSumC f x / (J.piDC x : ℂ) - J.charSumC app x / (J.piDC x : ℂ)‖ +
        (‖J.charSumC app x / (J.piDC x : ℂ) - J.haarIntegral app / (J.muC : ℂ)‖ +
          ‖J.haarIntegral app / (J.muC : ℂ) - J.haarIntegral f / (J.muC : ℂ)‖) :=
      add_le_add le_rfl (norm_add_le _ _)
    _ < ε := by linarith

theorem theorem_3_5_pushforward_forms (P : FormPushforwardContext) :
    P.pushforwardHaarC 1 = (P.base.muC : ℂ) ∧
    (P.base.C.Nonempty → ∀ f : C(P.G', ℂ), IsClassFunction f →
      Tendsto (fun x : ℝ => P.formCharSumC f x / (P.base.piDC x : ℂ)) atTop
        (nhds (P.pushforwardHaarC f / (P.base.muC : ℂ)))) := by
  have hBase := theorem_3_5_joint_sato_tate P.base
  refine ⟨?_, fun hNe f hf => ?_⟩
  · unfold FormPushforwardContext.pushforwardHaarC
    have h1 : P.base.indicatorCont * (1 : C(P.G', ℂ)).comp ⟨P.φ, P.hCont⟩ = P.base.indicatorCont := by
      ext k; simp
    rw [h1]
    exact joint_haarK_indicator_eq_muC P.base
  · have hClass : IsClassFunction (f.comp ⟨P.φ, P.hCont⟩) := fun g k => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, map_mul, map_inv]
      exact hf (P.φ g) (P.φ k)
    exact hBase.2.2.2.2.2.2 hNe (f.comp ⟨P.φ, P.hCont⟩) hClass

private lemma clifford_orbit_traceH_eq_traceK {Place : Type}
    (C : CliffordOrbitContext Place) (v : Place) :
    C.traceH v 1 = C.traceK v 1 := by
  classical
  unfold CliffordOrbitContext.traceH CliffordOrbitContext.traceK
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hFix : C.fixedCoset o v 1 y
  · simp only [hFix, ↓reduceDIte]
    have hFixSmul : C.frobLabel v • y = y := by
      have hmem : (Quotient.out y)⁻¹ * (C.frobLabel v) ^ 1 * Quotient.out y ∈ C.stab o := hFix
      rw [pow_one] at hmem
      have hinv : (Quotient.out y)⁻¹ * ((C.frobLabel v)⁻¹ * Quotient.out y) ∈ C.stab o := by
        simpa [mul_assoc] using (C.stab o).inv_mem hmem
      have hmk := QuotientGroup.eq.mpr hinv
      have h1 : (C.frobLabel v)⁻¹ • y = y := by
        change (QuotientGroup.mk (Quotient.out y) : C.signTorus.GD ⧸ C.stab o) =
          (C.frobLabel v)⁻¹ • (QuotientGroup.mk (Quotient.out y) : C.signTorus.GD ⧸ C.stab o) at hmk
        rw [QuotientGroup.out_eq' y] at hmk
        exact hmk.symm
      have := congrArg (C.frobLabel v • ·) h1
      simpa [smul_inv_smul] using this.symm
    have hTrEq : Matrix.trace (orbitMatrixProd (C.stepH o v) (C.frobLabel v) 1 y) =
        Matrix.trace (orbitMatrixProd (C.stepK o v) (C.frobLabel v) 1 y) := by
      simp only [orbitMatrixProd, pow_zero, one_smul, Matrix.mul_one, C.hStepConj o v y, hFixSmul]
      rw [Matrix.trace_mul_cycle, C.hConjInv' o v y, Matrix.one_mul]
    have hMonEq : monomialCharacter (C.nLift o)
          (fun i => orbitScalarProd (fun z => C.stepEH o v z i) (C.frobLabel v) 1 y) =
        monomialCharacter (C.nLift o)
          (fun i => orbitScalarProd (fun z => C.stepEK o v z i) (C.frobLabel v) 1 y) := by
      unfold monomialCharacter
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hni : C.nLift o i = 0
      · simp [hni]
      · have hper1 : Function.minimalPeriod
            (fun q : C.signTorus.GD ⧸ C.stab o => C.frobLabel v • q) y = 1 :=
          Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hFixSmul
        have hAgree := C.hFirstReturnCMAgree o v y i (C.hNLiftSurv o i hni)
        rw [hper1] at hAgree
        dsimp only
        rw [hAgree]
    rw [hTrEq, hMonEq]
  · simp [hFix]

private lemma clifford_invDimH_eq_invDimK {Place : Type}
    (C : CliffordOrbitContext Place) :
    C.invDimH = C.invDimK := by
  unfold CliffordOrbitContext.invDimH CliffordOrbitContext.invDimK
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases ht : C.isTrivialBType o
  · simp only [ht, ↓reduceIte]
    let e : (C.rho o).inducedFixedSubspace (C.stab o) ≃ₗ[ℂ] (C.rho o).fixedSubspace :=
      { toFun := fun f => ⟨f.1 1, fun s => by
          have h1 := f.2.1 1 s⁻¹
          have h2 := f.2.2 (s⁻¹ : C.signTorus.GD) 1
          simp only [one_mul, mul_one, inv_inv, Subgroup.coe_inv] at h1 h2
          rw [h2] at h1
          exact h1.symm⟩
        invFun := fun v => ⟨fun _ => v.1, fun _ s => (v.2 s⁻¹).symm, fun _ _ => rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => Subtype.ext (funext fun x => by
          have := f.2.2 x 1
          simpa using this.symm)
        right_inv := fun _ => rfl }
    exact (LinearEquiv.finrank_eq e).symm
  · simp [ht]

theorem theorem_3_5_all_rep_sato_tate_application (A : AllRepJointSatoTateContext) :
    (∀ (d : ℕ) (U : UnitaryMatrixRep A.K d)
      (hCont : Continuous (fun k : A.K => Matrix.trace (U.ρ k))),
      (fun x : ℝ =>
        A.charSumC ⟨fun k => Matrix.trace (U.ρ k), hCont⟩ x -
          (A.piD x : ℂ) *
            A.haarIntegral ⟨fun k => Matrix.trace (U.ρ k), hCont⟩)
        =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x))) ∧
    (A.C.Nonempty → ∀ f : C(A.K, ℂ), IsClassFunction f →
      Tendsto (fun x : ℝ => A.charSumC f x / (A.piDC x : ℂ))
        atTop (nhds (A.haarIntegral f / (A.muC : ℂ)))) ∧
    (∀ (G' : Type) [Group G'] [TopologicalSpace G'] [CompactSpace G'] [IsTopologicalGroup G']
      (φ : A.K →* G') (hCont : Continuous φ) (_hSurj : Function.Surjective φ),
      A.haarK (A.indicatorCont * (1 : C(G', ℂ)).comp ⟨φ, hCont⟩) = (A.muC : ℂ) ∧
      (A.C.Nonempty → ∀ f : C(G', ℂ), IsClassFunction f →
        Tendsto (fun x : ℝ =>
          (∑ v ∈ (A.samples x).filter (fun v => A.projQ (A.frobK v) ∈ A.C),
            f (φ (A.frobK v))) / (A.piDC x : ℂ))
          atTop (nhds (A.haarK (A.indicatorCont * f.comp ⟨φ, hCont⟩) / (A.muC : ℂ))))) := by
  let J : JointSatoTateContext :=
    { scope := A.scope
      K := A.K
      Q := A.Q
      projQ := A.projQ
      hProjCont := A.hProjCont
      hProjSurj := A.hProjSurj
      C := A.C
      hConjInv := A.hConjInv
      numChars := A.numChars
      coeff := A.coeff
      χ := A.χ
      hIndicatorExpand := A.hIndicatorExpand
      haarK := A.haarK
      hHaarOne := A.hHaarOne
      hHaarLeftInv := A.hHaarLeftInv
      hHaarAbs := A.hHaarAbs
      hHaarMono := A.hHaarMono
      Sample := A.Sample
      samples := A.samples
      frobK := A.frobK
      CharIdx := A.IrredIdx
      charK := A.irredChar
      hCharClass := A.hIrredClass
      hCharDense := A.hIrredDense
      charField := fun j i => (A.repComp j i).complementField
      hAllCharSum := fun j i x => by
        rw [A.hRepHaarEqInv j i, A.hRepSameSampleSum j i x]
        have hpt : ∀ v : A.Sample,
            (A.repComp j i).complementField.bD (A.placeOf j i v) 1 =
              A.χ i (A.projQ (A.frobK v)) * A.irredChar j (A.frobK v) -
                ((A.repComp j i).clifford.invDimK : ℂ) := by
          intro v
          rw [(A.repComp j i).hComplementTrace (A.placeOf j i v) 1 le_rfl,
            clifford_orbit_traceH_eq_traceK (A.repComp j i).clifford (A.placeOf j i v),
            clifford_invDimH_eq_invDimK (A.repComp j i).clifford,
            A.hRepTraceK j i v]
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          Complex.ofReal_natCast]
        ring
      trivField := fun i => (A.trivComp i).complementField
      hTrivFieldSum := fun i x => by
        rw [A.hTrivHaarEqInv i, A.hTrivSameSampleSum i x]
        have hpt : ∀ v : A.Sample,
            (A.trivComp i).complementField.bD (A.trivPlaceOf i v) 1 =
              A.χ i (A.projQ (A.frobK v)) - ((A.trivComp i).clifford.invDimK : ℂ) := by
          intro v
          rw [(A.trivComp i).hComplementTrace (A.trivPlaceOf i v) 1 le_rfl,
            clifford_orbit_traceH_eq_traceK (A.trivComp i).clifford (A.trivPlaceOf i v),
            clifford_invDimH_eq_invDimK (A.trivComp i).clifford,
            A.hTrivTraceK i v]
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          Complex.ofReal_natCast]
        ring
      hPiDGrowth := A.hPiDGrowth
      hPiDPos := A.hPiDPos }
  have hBase := theorem_3_5_joint_sato_tate J
  refine ⟨fun d U hCont => ?_, hBase.2.2.2.2.2.2,
    fun G' _ _ _ _ φ hCont hSurj => theorem_3_5_pushforward_forms
      { base := J, G' := G', φ := φ, hCont := hCont, hSurj := hSurj }⟩
  obtain ⟨s, mult, hEq⟩ := A.hExactDecomp d U hCont
  let fU : C(A.K, ℂ) := ⟨fun k => Matrix.trace (U.ρ k), hCont⟩
  have hFunEq : fU = ∑ j ∈ s, (mult j : ℂ) • A.irredChar j := by
    ext k
    change Matrix.trace (U.ρ k) = (∑ j ∈ s, (mult j : ℂ) • A.irredChar j) k
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact hEq k
  change (fun x : ℝ =>
      J.charSumC fU x - (J.piD x : ℂ) * J.haarIntegral fU) =O[atTop] _
  rw [hFunEq]
  exact hBase.2.2.2.2.1 s (fun j => (mult j : ℂ))

/-! ### Noncrossing pairings: SL_2-invariance, leading-word independence & spanning (Thm. 3.6) -/

private lemma partner_lt_of_not_lt {m : ℕ} (P : NoncrossingPairing m)
    {i : Fin (2 * m)} (h : ¬ i < P.partner i) : P.partner i < i :=
  lt_of_le_of_ne (le_of_not_gt h) (P.hNoFix i)

/-- Single-pair `SL_2(ℚ)`-invariance of `alt2Form`. -/
private lemma sl2_alt2Form_inv (A : Matrix (Fin 2) (Fin 2) ℚ) (hA : A.det = 1)
    (w₁ w₂ : Fin 2) :
    (∑ u : Fin 2 × Fin 2, A u.1 w₁ * A u.2 w₂ * alt2Form u.1 u.2) = alt2Form w₁ w₂ := by
  rw [Fintype.sum_prod_type]
  rw [Matrix.det_fin_two] at hA
  fin_cases w₁ <;> fin_cases w₂ <;>
    simp [Fin.sum_univ_two, alt2Form] <;> linarith

/-- Equivalence decomposing `(Fin (2 * m) → Fin 2)` into independent `(Fin 2 × Fin 2)` choices
indexed by left endpoints `{i | i < P.partner i}`. -/
private def pairingWordEquiv {m : ℕ} (P : NoncrossingPairing m) :
    (Fin (2 * m) → Fin 2) ≃
      ({i : Fin (2 * m) // i < P.partner i} → Fin 2 × Fin 2) where
  toFun u i := (u i.1, u (P.partner i.1))
  invFun g k :=
    if hk : k < P.partner k then (g ⟨k, hk⟩).1
    else (g ⟨P.partner k, by rw [P.hInvol k]; exact partner_lt_of_not_lt P hk⟩).2
  left_inv u := by
    funext k
    by_cases hk : k < P.partner k
    · simp [hk]
    · simp [hk, P.hInvol k]
  right_inv g := by
    funext ⟨i, hi⟩
    have hnot : ¬ P.partner i < P.partner (P.partner i) := by
      rw [P.hInvol i]
      exact not_lt.mpr hi.le
    simp only [hi, ↓reduceDIte, hnot]
    have hpair : (⟨P.partner (P.partner i), by rw [P.hInvol]; exact hi⟩ :
        {k : Fin (2 * m) // k < P.partner k}) = ⟨i, hi⟩ :=
      Subtype.ext (P.hInvol i)
    rw [hpair]

/-- Every noncrossing pairing tensor `P.altTensor` is `SL_2(ℚ)`-invariant. -/
private theorem altTensor_sl2_invariant {m : ℕ} (P : NoncrossingPairing m)
    (A : Matrix (Fin 2) (Fin 2) ℚ) (hA : A.det = 1) :
    sl2TensorAct A P.altTensor = P.altTensor := by
  classical
  funext w
  unfold sl2TensorAct NoncrossingPairing.altTensor
  let L := Finset.univ.filter (fun i : Fin (2 * m) => i < P.partner i)
  have hFactorA : ∀ u : Fin (2 * m) → Fin 2,
      (∏ k : Fin (2 * m), A (u k) (w k)) =
        ∏ i : {i : Fin (2 * m) // i < P.partner i},
          (A (u i.1) (w i.1) * A (u (P.partner i.1)) (w (P.partner i.1))) := by
    intro u
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin (2 * m) => k < P.partner k)]
    have hRight : (∏ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => ¬ k < P.partner k), A (u k) (w k)) =
        ∏ i ∈ Finset.univ.filter (fun k : Fin (2 * m) => k < P.partner k),
          A (u (P.partner i)) (w (P.partner i)) := by
      refine Finset.prod_nbij P.partner ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [P.hInvol k]
        exact partner_lt_of_not_lt P hk
      · intro a _ b _ hab
        have := congrArg P.partner hab
        rwa [P.hInvol a, P.hInvol b] at this
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨P.partner i, ?_, P.hInvol i⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [P.hInvol i]
        exact not_lt.mpr hi.le
      · intro k _
        rw [P.hInvol k]
    rw [hRight, ← Finset.prod_mul_distrib]
    exact Finset.prod_subtype (Finset.univ.filter (fun k : Fin (2 * m) => k < P.partner k))
      (p := fun k : Fin (2 * m) => k < P.partner k)
      (fun k => by simp)
      (fun k => A (u k) (w k) * A (u (P.partner k)) (w (P.partner k)))
  have hFactorAlt : ∀ u : Fin (2 * m) → Fin 2,
      (∏ i : Fin (2 * m), if i < P.partner i then alt2Form (u i) (u (P.partner i)) else 1) =
        ∏ i : {i : Fin (2 * m) // i < P.partner i}, alt2Form (u i.1) (u (P.partner i.1)) := by
    intro u
    rw [← Finset.prod_filter]
    exact Finset.prod_subtype (Finset.univ.filter (fun k : Fin (2 * m) => k < P.partner k))
      (p := fun k : Fin (2 * m) => k < P.partner k)
      (fun k => by simp)
      (fun k => alt2Form (u k) (u (P.partner k)))
  have hSumRew :
      (∑ u : Fin (2 * m) → Fin 2,
          (∏ k : Fin (2 * m), A (u k) (w k)) *
            ∏ i : Fin (2 * m), if i < P.partner i then alt2Form (u i) (u (P.partner i)) else 1) =
      ∑ g : ({i : Fin (2 * m) // i < P.partner i} → Fin 2 × Fin 2),
        ∏ i : {i : Fin (2 * m) // i < P.partner i},
          (A (g i).1 (w i.1) * A (g i).2 (w (P.partner i.1)) * alt2Form (g i).1 (g i).2) := by
    refine Fintype.sum_equiv (pairingWordEquiv P) _ _ fun u => ?_
    rw [hFactorA u, hFactorAlt u, ← Finset.prod_mul_distrib]
    rfl
  rw [hSumRew, ← Fintype.prod_sum (f := fun (i : {i : Fin (2 * m) // i < P.partner i})
      (p : Fin 2 × Fin 2) => A p.1 (w i.1) * A p.2 (w (P.partner i.1)) * alt2Form p.1 p.2),
    hFactorAlt w]
  refine Finset.prod_congr rfl fun i _ => sl2_alt2Form_inv A hA (w i.1) (w (P.partner i.1))

private def LexLt {n : ℕ} (w₁ w₂ : Fin n → Fin 2) : Prop :=
  ∃ k : Fin n, (∀ i : Fin n, i < k → w₁ i = w₂ i) ∧ w₁ k < w₂ k

private theorem altTensor_leadingWord {m : ℕ} (P : NoncrossingPairing m) :
    P.altTensor P.leadingWord = 1 := by
  unfold NoncrossingPairing.altTensor
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases hlt : i < P.partner i
  · simp only [hlt, ↓reduceIte]
    have h0 : P.leadingWord i = 0 := by simp [NoncrossingPairing.leadingWord, hlt]
    have hnot : ¬ P.partner i < P.partner (P.partner i) := by
      rw [P.hInvol i]; exact not_lt.mpr hlt.le
    have h1 : P.leadingWord (P.partner i) = 1 := by simp [NoncrossingPairing.leadingWord, hnot]
    simp [alt2Form, h0, h1]
  · simp [hlt]

private theorem altTensor_zero_of_lexLt {m : ℕ} (P : NoncrossingPairing m)
    {w : Fin (2 * m) → Fin 2} (hlt : LexLt w P.leadingWord) :
    P.altTensor w = 0 := by
  rcases hlt with ⟨k, hpref, hk⟩
  have hwk : w k = 0 ∧ P.leadingWord k = 1 := by
    have h1 := (w k).isLt
    have h2 := (P.leadingWord k).isLt
    have hlt' : (w k : ℕ) < (P.leadingWord k : ℕ) := hk
    constructor <;> ext <;> omega
  have hnot : ¬ k < P.partner k := by
    intro hlt'
    have : P.leadingWord k = 0 := by simp [NoncrossingPairing.leadingWord, hlt']
    rw [hwk.2] at this
    exact absurd this (by decide)
  set l : Fin (2 * m) := P.partner k
  have hlk : l < k := partner_lt_of_not_lt P hnot
  have hpl : P.partner l = k := P.hInvol k
  have hwl : w l = 0 := by
    rw [hpref l hlk]
    simp [NoncrossingPairing.leadingWord, hpl, hlk]
  unfold NoncrossingPairing.altTensor
  refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
  have hltl : l < P.partner l := by rw [hpl]; exact hlk
  simp [hpl, hlk, hwl, hwk.1, alt2Form]

private theorem leadingWord_injective {m : ℕ} :
    Function.Injective (@NoncrossingPairing.leadingWord m) := by
  intro P₁ P₂ hEq
  have hNoStrict : ∀ (Q₁ Q₂ : NoncrossingPairing m),
      Q₁.leadingWord = Q₂.leadingWord →
      ∀ r : Fin (2 * m), Q₁.partner r < r → ¬ (Q₁.partner r < Q₂.partner r) := by
    intro Q₁ Q₂ hLW r h1r hlt12
    have h2r : Q₂.partner r < r := by
      have hnot1 : ¬ r < Q₁.partner r := not_lt.mpr h1r.le
      have h1 : Q₁.leadingWord r = 1 := by simp [NoncrossingPairing.leadingWord, hnot1]
      rw [hLW] at h1
      have hnot2 : ¬ r < Q₂.partner r := by
        intro h
        have : Q₂.leadingWord r = 0 := by simp [NoncrossingPairing.leadingWord, h]
        rw [h1] at this
        exact absurd this (by decide)
      exact partner_lt_of_not_lt Q₂ hnot2
    set l₁ := Q₁.partner r
    set l₂ := Q₂.partner r
    let I0 := Finset.univ.filter (fun x : Fin (2 * m) => l₂ ≤ x ∧ x < r ∧ Q₁.leadingWord x = 0)
    let I1 := Finset.univ.filter (fun x : Fin (2 * m) => l₂ ≤ x ∧ x < r ∧ Q₁.leadingWord x = 1)
    let J0 := Finset.univ.filter (fun x : Fin (2 * m) => l₂ < x ∧ x < r ∧ Q₂.leadingWord x = 0)
    let J1 := Finset.univ.filter (fun x : Fin (2 * m) => l₂ < x ∧ x < r ∧ Q₂.leadingWord x = 1)
    have hI0_le_I1 : I0.card ≤ I1.card := by
      refine Finset.card_le_card_of_injOn Q₁.partner ?_ ?_
      · intro x hx
        simp only [I0, I1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hxlt : x < Q₁.partner x := by
          by_contra hnot
          have : Q₁.leadingWord x = 1 := by simp [NoncrossingPairing.leadingWord, hnot]
          rw [hx.2.2] at this
          exact absurd this (by decide)
        have hlt_r : Q₁.partner x < r := by
          have := Q₁.hNoncross l₁ x (lt_of_lt_of_le hlt12 hx.1) (by rw [Q₁.hInvol r]; exact hx.2.1)
          rwa [Q₁.hInvol r] at this
        have hpx1 : Q₁.leadingWord (Q₁.partner x) = 1 := by
          simp [NoncrossingPairing.leadingWord, Q₁.hInvol x, not_lt.mpr hxlt.le]
        exact ⟨le_trans hx.1 hxlt.le, hlt_r, hpx1⟩
      · intro x _ y _ hxy
        have := congrArg Q₁.partner hxy
        rwa [Q₁.hInvol x, Q₁.hInvol y] at this
    have hJ1_le_J0 : J1.card ≤ J0.card := by
      refine Finset.card_le_card_of_injOn Q₂.partner ?_ ?_
      · intro x hx
        simp only [J0, J1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hnot : ¬ x < Q₂.partner x := by
          intro hlt
          have : Q₂.leadingWord x = 0 := by simp [NoncrossingPairing.leadingWord, hlt]
          rw [hx.2.2] at this
          exact absurd this (by decide)
        have hpx_lt : Q₂.partner x < x := partner_lt_of_not_lt Q₂ hnot
        have hl2_lt : l₂ < Q₂.partner x := by
          by_contra hle
          push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt_l2
          · have hxr := congrArg Q₂.partner heq
            rw [Q₂.hInvol x, Q₂.hInvol r] at hxr
            exact hx.2.1.ne hxr
          · have hc := Q₂.hNoncross (Q₂.partner x) l₂ hlt_l2 (by rw [Q₂.hInvol x]; exact hx.1)
            rw [Q₂.hInvol x, Q₂.hInvol r] at hc
            exact not_lt.mpr hx.2.1.le hc
        have hpx0 : Q₂.leadingWord (Q₂.partner x) = 0 := by
          simp [NoncrossingPairing.leadingWord, Q₂.hInvol x, hpx_lt]
        exact ⟨hl2_lt, lt_trans hpx_lt hx.2.1, hpx0⟩
      · intro x _ y _ hxy
        have := congrArg Q₂.partner hxy
        rwa [Q₂.hInvol x, Q₂.hInvol y] at this
    have hl2_zero : Q₂.leadingWord l₂ = 0 := by
      dsimp [NoncrossingPairing.leadingWord, l₂]
      rw [Q₂.hInvol r]
      exact ite_eq_left_iff.mpr (fun hn => absurd h2r hn)
    have hI0_eq : I0 = insert l₂ J0 := by
      ext x
      simp only [I0, J0, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and, hLW]
      constructor
      · rintro ⟨hle, hlt, h0⟩
        rcases eq_or_lt_of_le hle with rfl | hgt
        · left; rfl
        · right; exact ⟨hgt, hlt, h0⟩
      · rintro (rfl | ⟨hgt, hlt, h0⟩)
        · exact ⟨le_rfl, h2r, hl2_zero⟩
        · exact ⟨hgt.le, hlt, h0⟩
    have hl2_not_J0 : l₂ ∉ J0 := by simp [J0]
    have hI1_eq : I1 = J1 := by
      ext x
      simp only [I1, J1, Finset.mem_filter, Finset.mem_univ, true_and, hLW]
      constructor
      · rintro ⟨hle, hlt, h1⟩
        rcases eq_or_lt_of_le hle with rfl | hgt
        · rw [hl2_zero] at h1; exact absurd h1 (by decide)
        · exact ⟨hgt, hlt, h1⟩
      · rintro ⟨hgt, hlt, h1⟩
        exact ⟨hgt.le, hlt, h1⟩
    rw [hI0_eq, Finset.card_insert_of_notMem hl2_not_J0, hI1_eq] at hI0_le_I1
    omega
  have hRight : ∀ r : Fin (2 * m), P₁.partner r < r → P₁.partner r = P₂.partner r := by
    intro r h1r
    have h2r : P₂.partner r < r := by
      have h1 : P₁.leadingWord r = 1 := by simp [NoncrossingPairing.leadingWord, not_lt.mpr h1r.le]
      rw [hEq] at h1
      have hnot2 : ¬ r < P₂.partner r := by
        intro h
        have h0 : P₂.leadingWord r = 0 := by simp [NoncrossingPairing.leadingWord, h]
        rw [h1] at h0; exact absurd h0 (by decide)
      exact partner_lt_of_not_lt P₂ hnot2
    have hle1 : ¬ (P₁.partner r < P₂.partner r) := hNoStrict P₁ P₂ hEq r h1r
    have hle2 : ¬ (P₂.partner r < P₁.partner r) := hNoStrict P₂ P₁ hEq.symm r h2r
    exact le_antisymm (not_lt.mp hle2) (not_lt.mp hle1)
  cases P₁ with | mk p₁ hi₁ hf₁ hn₁ =>
  cases P₂ with | mk p₂ hi₂ hf₂ hn₂ =>
  congr 1
  funext i
  by_cases hlt : p₁ i < i
  · exact hRight i hlt
  · have hilt : i < p₁ i := lt_of_le_of_ne (le_of_not_gt hlt) (hf₁ i).symm
    have hpr : p₁ (p₁ i) < p₁ i := by rw [hi₁ i]; exact hilt
    have h2 : p₁ (p₁ i) = p₂ (p₁ i) := hRight (p₁ i) hpr
    rw [hi₁ i] at h2
    have h3 := congrArg p₂ h2
    rw [hi₂ (p₁ i)] at h3
    exact h3.symm

private lemma lexLt_trichotomy {n : ℕ} (w₁ w₂ : Fin n → Fin 2) (hne : w₁ ≠ w₂) :
    LexLt w₁ w₂ ∨ LexLt w₂ w₁ := by
  have hex : ∃ k : Fin n, w₁ k ≠ w₂ k := by
    by_contra hall
    apply hne
    funext k
    by_contra hk
    exact hall ⟨k, hk⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun k => w₁ k ≠ w₂ k)
  have hS : S.Nonempty := by
    rcases hex with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k0 := S.min' hS
  have hk0_ne : w₁ k0 ≠ w₂ k0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hpref : ∀ i : Fin n, i < k0 → w₁ i = w₂ i := by
    intro i hi
    by_contra hne_i
    have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
    exact not_lt.mpr (Finset.min'_le S i hi_mem) hi
  rcases lt_or_gt_of_ne hk0_ne with hlt | hgt
  · left; exact ⟨k0, hpref, hlt⟩
  · right; exact ⟨k0, fun i hi => (hpref i hi).symm, hgt⟩

private lemma lexLt_trans {n : ℕ} {w₁ w₂ w₃ : Fin n → Fin 2}
    (h12 : LexLt w₁ w₂) (h23 : LexLt w₂ w₃) : LexLt w₁ w₃ := by
  rcases h12 with ⟨k₁, hp₁, hlt₁⟩
  rcases h23 with ⟨k₂, hp₂, hlt₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · refine ⟨k₁, fun i hi => (hp₁ i hi).trans (hp₂ i (lt_trans hi hlt)), ?_⟩
    rw [← hp₂ k₁ hlt]; exact hlt₁
  · exact ⟨k₁, fun i hi => (hp₁ i hi).trans (hp₂ i hi), lt_trans hlt₁ hlt₂⟩
  · refine ⟨k₂, fun i hi => (hp₁ i (lt_trans hi hgt)).trans (hp₂ i hi), ?_⟩
    rw [hp₁ k₂ hgt]; exact hlt₂

private lemma exists_lex_min_pairing {m : ℕ} (s : Finset (NoncrossingPairing m)) (hs : s.Nonempty) :
    ∃ P₀ ∈ s, ∀ P ∈ s, P ≠ P₀ → LexLt P₀.leadingWord P.leadingWord := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨P₀, hP₀t, hmin⟩ := ih ht
      have hne : a.leadingWord ≠ P₀.leadingWord :=
        fun h => ha (leadingWord_injective h ▸ hP₀t)
      rcases lexLt_trichotomy a.leadingWord P₀.leadingWord hne with hlt | hgt
      · refine ⟨a, Finset.mem_insert_self a t, fun P hP hPa => ?_⟩
        rcases Finset.mem_insert.mp hP with rfl | hPt
        · exact absurd rfl hPa
        · by_cases hPP₀ : P = P₀
          · subst hPP₀; exact hlt
          · exact lexLt_trans hlt (hmin P hPt hPP₀)
      · refine ⟨P₀, Finset.mem_insert_of_mem hP₀t, fun P hP hPP₀ => ?_⟩
        rcases Finset.mem_insert.mp hP with rfl | hPt
        · exact hgt
        · exact hmin P hPt hPP₀
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      refine ⟨a, Finset.mem_singleton_self a, fun P hP hne => ?_⟩
      exact absurd (Finset.mem_singleton.mp hP) hne

private theorem altTensor_linearIndependent (m : ℕ) :
    LinearIndependent ℚ (fun P : NoncrossingPairing m => P.altTensor) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum P hPs
  by_contra hc_ne
  let supp : Finset (NoncrossingPairing m) := s.filter (fun Q => c Q ≠ 0)
  have hsupp_ne : supp.Nonempty := ⟨P, Finset.mem_filter.mpr ⟨hPs, hc_ne⟩⟩
  obtain ⟨P₀, hP₀_mem, hP₀_min⟩ := exists_lex_min_pairing supp hsupp_ne
  have hP₀_ne : c P₀ ≠ 0 := (Finset.mem_filter.mp hP₀_mem).2
  have heval := congrFun hsum P₀.leadingWord
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hsplit : (∑ Q ∈ s, c Q * Q.altTensor P₀.leadingWord) =
      c P₀ * P₀.altTensor P₀.leadingWord := by
    rw [Finset.sum_eq_single P₀]
    · intro Q hQs hQP₀
      by_cases hcQ : c Q = 0
      · simp [hcQ]
      · have hQsupp : Q ∈ supp := Finset.mem_filter.mpr ⟨hQs, hcQ⟩
        rw [altTensor_zero_of_lexLt Q (hP₀_min Q hQsupp hQP₀), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_filter.mp hP₀_mem).1 hnot
  rw [hsplit, altTensor_leadingWord P₀, mul_one] at heval
  exact hP₀_ne heval

theorem theorem_3_6_catalan_sl2_invariants (m : ℕ) :
    (m + 1) * sl2InvMultiplicity m = Nat.choose (2 * m) m ∧
    0 < sl2InvMultiplicity m ∧
    (∀ (P : NoncrossingPairing m) (A : Matrix (Fin 2) (Fin 2) ℚ),
      A.det = 1 → sl2TensorAct A P.altTensor = P.altTensor) ∧
    LinearIndependent ℚ (fun P : NoncrossingPairing m => P.altTensor) ∧
    (∀ W : Submodule ℚ ((Fin (2 * m) → Fin 2) → ℚ),
      (∀ P : NoncrossingPairing m, P.altTensor ∈ W) →
      Module.finrank ℚ W ≤ Nat.card (NoncrossingPairing m) →
      Submodule.span ℚ (Set.range (fun P : NoncrossingPairing m => P.altTensor)) = W) := by
  have hCat : (m + 1) * sl2InvMultiplicity m = Nat.choose (2 * m) m ∧ 0 < sl2InvMultiplicity m := by
    cases m with
    | zero => simp [sl2InvMultiplicity]
    | succ k =>
      have h2 := Nat.choose_succ_right_eq (2 * (k + 1)) k
      have hsub : 2 * (k + 1) - k = k + 2 := by omega
      rw [hsub] at h2
      have hmul : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
          (k + 2) * Nat.choose (2 * (k + 1)) k := by linarith
      have hid : (k + 1 + 1) * sl2InvMultiplicity (k + 1) = Nat.choose (2 * (k + 1)) (k + 1) := by
        simp only [sl2InvMultiplicity, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have hadd : (k + 2) * Nat.choose (2 * (k + 1)) (k + 1) =
            (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) + Nat.choose (2 * (k + 1)) (k + 1) := by ring
        rw [Nat.mul_sub_left_distrib, ← hmul, hadd, Nat.add_sub_cancel_left]
      refine ⟨hid, ?_⟩
      have hpos : 0 < Nat.choose (2 * (k + 1)) (k + 1) := Nat.choose_pos (by omega)
      nlinarith
  have hLI := altTensor_linearIndependent m
  refine ⟨hCat.1, hCat.2, fun P A hA => altTensor_sl2_invariant P A hA, hLI,
    fun W hMem hFinLe => ?_⟩
  have hLe : Submodule.span ℚ (Set.range (fun P : NoncrossingPairing m => P.altTensor)) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨P, rfl⟩
    exact hMem P
  have hSpanFin : Module.finrank ℚ
      (Submodule.span ℚ (Set.range (fun P : NoncrossingPairing m => P.altTensor))) =
      Nat.card (NoncrossingPairing m) := by
    have : Fintype (NoncrossingPairing m) := Fintype.ofFinite _
    rw [finrank_span_eq_card hLI, Nat.card_eq_fintype_card]
  have hFinGe : Module.finrank ℚ
      (Submodule.span ℚ (Set.range (fun P : NoncrossingPairing m => P.altTensor))) ≤
      Module.finrank ℚ W := Submodule.finrank_mono hLe
  exact Submodule.eq_of_le_of_finrank_eq hLe (le_antisymm hFinGe (by omega))

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-! ### Part 1: Explicit Catalan Bijection `Nat.card (NoncrossingPairing m) = catalan m` -/

private lemma card_even_of_fixed_point_free_invol {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hinvol : ∀ x ∈ s, f (f x) = x)
    (hnofix : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  classical
  induction h : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hs : s = ∅
    · rw [← h, hs, Finset.card_empty]
      exact ⟨0, rfl⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hfa : f a ∈ s := hmem a ha
      have hne : f a ≠ a := hnofix a ha
      let t : Finset α := (s.erase a).erase (f a)
      have hfa_er : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne, hfa⟩
      have hcard_t : t.card + 2 = s.card := by
        have h1 : t.card + 1 = (s.erase a).card := Finset.card_erase_add_one hfa_er
        have h2 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
        omega
      have ht_lt : t.card < n := by omega
      have hmem_t : ∀ x ∈ t, f x ∈ t := by
        intro x hx
        have hx1 : x ≠ f a := (Finset.mem_erase.mp hx).1
        have hx2 := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
        have hxs : x ∈ s := hx2.2
        have hxa : x ≠ a := hx2.1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hxs⟩⟩
        · intro hfx
          have := congrArg f hfx
          rw [hinvol x hxs, hinvol a ha] at this
          exact hxa this
        · intro hfx
          have := congrArg f hfx
          rw [hinvol x hxs] at this
          exact hx1 this
      have heven_t : Even t.card :=
        ih t.card ht_lt t hmem_t
          (fun x hx => hinvol x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          (fun x hx => hnofix x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))) rfl
      rcases heven_t with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

private lemma partner_zero_odd {k : ℕ} (P : NoncrossingPairing (k + 1)) :
    ∃ i : Fin (k + 1), (P.partner ⟨0, by omega⟩).val = 2 * i.val + 1 := by
  let z : Fin (2 * (k + 1)) := ⟨0, by omega⟩
  let r : Fin (2 * (k + 1)) := P.partner z
  have hz_lt_r : z < r := by
    have hne : r ≠ z := P.hNoFix z
    exact Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
  let s : Finset (Fin (2 * (k + 1))) := Finset.univ.filter (fun x => z < x ∧ x < r)
  have hmem : ∀ x ∈ s, P.partner x ∈ s := by
    intro x hx
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨?_, P.hNoncross z x hx.1 hx.2⟩
    have hne : P.partner x ≠ z := by
      intro h
      have h1 := congrArg P.partner h
      rw [P.hInvol x] at h1
      exact hx.2.ne h1
    exact Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
  have heven : Even s.card :=
    card_even_of_fixed_point_free_invol s P.partner hmem (fun x _ => P.hInvol x)
      (fun x _ => P.hNoFix x)
  have hscard : s.card = r.val - 1 := by
    have hbij : s.card = (Finset.Ioo 0 r.val).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_Ioo.mpr ⟨hx.1, hx.2⟩
      · intro a _ b _ hab
        exact Fin.ext hab
      · intro m hm
        rcases Finset.mem_Ioo.mp hm with ⟨h0, hmr⟩
        refine ⟨⟨m, lt_trans hmr r.isLt⟩, ?_, rfl⟩
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h0, hmr⟩
    rw [hbij, Nat.card_Ioo]
    omega
  rcases heven with ⟨i, hi⟩
  have hrv : r.val = 2 * i + 1 := by omega
  have hilt : i < k + 1 := by have := r.isLt; omega
  exact ⟨⟨i, hilt⟩, hrv⟩

private lemma partner_between_lt {m : ℕ} (P : NoncrossingPairing m)
    {a b x : Fin (2 * m)} (hab : P.partner a = b) (_hlt : a < b)
    (hax : a < x) (hxb : x < b) :
    a < P.partner x ∧ P.partner x < b := by
  have hpx_lt_b : P.partner x < b := by
    have h := P.hNoncross a x hax (hab ▸ hxb)
    rwa [hab] at h
  have ha_lt_px : a < P.partner x := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hpx_lt_a
    · have := congrArg P.partner heq
      rw [P.hInvol x, hab] at this
      exact hxb.ne this
    · have h := P.hNoncross (P.partner x) a hpx_lt_a (by rw [P.hInvol x]; exact hax)
      rw [P.hInvol x, hab] at h
      exact not_lt.mpr hxb.le h
  exact ⟨ha_lt_px, hpx_lt_b⟩

private lemma partner_gt_of_gt_zero {k : ℕ} (P : NoncrossingPairing (k + 1))
    {x : Fin (2 * (k + 1))} (hx : P.partner ⟨0, by omega⟩ < x) :
    P.partner ⟨0, by omega⟩ < P.partner x := by
  let z : Fin (2 * (k + 1)) := ⟨0, by omega⟩
  let r : Fin (2 * (k + 1)) := P.partner z
  have hz_lt_r : z < r := Nat.pos_of_ne_zero (fun h => P.hNoFix z (Fin.ext h))
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have := congrArg P.partner heq
    rw [P.hInvol x, P.hInvol z] at this
    exact (lt_trans hz_lt_r hx).ne' this
  · have hpx_ne_z : P.partner x ≠ z := by
      intro h
      have := congrArg P.partner h
      rw [P.hInvol x] at this
      exact hx.ne' this
    have hz_lt_px : z < P.partner x := Nat.pos_of_ne_zero (fun h0 => hpx_ne_z (Fin.ext h0))
    have h := P.hNoncross z (P.partner x) hz_lt_px hlt
    rw [P.hInvol x] at h
    exact not_lt.mpr hx.le h

private def joinPartnerFun {k : ℕ} (idx : Fin (k + 1))
    (P₁ : NoncrossingPairing idx.val) (P₂ : NoncrossingPairing (k - idx.val))
    (x : Fin (2 * (k + 1))) : Fin (2 * (k + 1)) :=
  if h0 : x.val = 0 then ⟨2 * idx.val + 1, by omega⟩
  else if h1 : x.val < 2 * idx.val + 1 then
    ⟨(P₁.partner ⟨x.val - 1, by omega⟩).val + 1, by
      have := (P₁.partner ⟨x.val - 1, by omega⟩).isLt; omega⟩
  else if h2 : x.val = 2 * idx.val + 1 then ⟨0, by omega⟩
  else
    ⟨2 * idx.val + 2 + (P₂.partner ⟨x.val - (2 * idx.val + 2), by omega⟩).val, by
      have := (P₂.partner ⟨x.val - (2 * idx.val + 2), by omega⟩).isLt; omega⟩

private lemma joinPartnerFun_zero {k : ℕ} (idx : Fin (k + 1))
    (P₁ : NoncrossingPairing idx.val) (P₂ : NoncrossingPairing (k - idx.val))
    {x : Fin (2 * (k + 1))} (h0 : x.val = 0) :
    joinPartnerFun idx P₁ P₂ x = ⟨2 * idx.val + 1, by omega⟩ := by
  unfold joinPartnerFun; simp only [h0, ↓reduceDIte]

private lemma joinPartnerFun_left {k : ℕ} (idx : Fin (k + 1))
    (P₁ : NoncrossingPairing idx.val) (P₂ : NoncrossingPairing (k - idx.val))
    {x : Fin (2 * (k + 1))} (h0 : x.val ≠ 0) (h1 : x.val < 2 * idx.val + 1) :
    joinPartnerFun idx P₁ P₂ x =
      ⟨(P₁.partner ⟨x.val - 1, by omega⟩).val + 1, by
        have := (P₁.partner ⟨x.val - 1, by omega⟩).isLt; omega⟩ := by
  unfold joinPartnerFun; simp only [h0, h1, ↓reduceDIte]

private lemma joinPartnerFun_mid {k : ℕ} (idx : Fin (k + 1))
    (P₁ : NoncrossingPairing idx.val) (P₂ : NoncrossingPairing (k - idx.val))
    {x : Fin (2 * (k + 1))} (h2 : x.val = 2 * idx.val + 1) :
    joinPartnerFun idx P₁ P₂ x = ⟨0, by omega⟩ := by
  unfold joinPartnerFun
  have hn0 : x.val ≠ 0 := by omega
  have hn1 : ¬ x.val < 2 * idx.val + 1 := by omega
  rw [dite_eq_right_of_eq_false (eq_false hn0), dite_eq_right_of_eq_false (eq_false hn1),
    dite_eq_left_of_eq_true (eq_true h2)]

private lemma joinPartnerFun_right {k : ℕ} (idx : Fin (k + 1))
    (P₁ : NoncrossingPairing idx.val) (P₂ : NoncrossingPairing (k - idx.val))
    {x : Fin (2 * (k + 1))} (hgt : 2 * idx.val + 1 < x.val) :
    joinPartnerFun idx P₁ P₂ x =
      ⟨2 * idx.val + 2 + (P₂.partner ⟨x.val - (2 * idx.val + 2), by omega⟩).val, by
        have := (P₂.partner ⟨x.val - (2 * idx.val + 2), by omega⟩).isLt; omega⟩ := by
  unfold joinPartnerFun
  have hn0 : x.val ≠ 0 := by omega
  have hn1 : ¬ x.val < 2 * idx.val + 1 := by omega
  have hn2 : x.val ≠ 2 * idx.val + 1 := by omega
  simp only [hn0, hn1, hn2, ↓reduceDIte]

private def joinNoncrossingPairing {k : ℕ} (idx : Fin (k + 1))
    (P₁ : NoncrossingPairing idx.val) (P₂ : NoncrossingPairing (k - idx.val)) :
    NoncrossingPairing (k + 1) where
  partner := joinPartnerFun idx P₁ P₂
  hInvol x := by
    by_cases h0 : x.val = 0
    · rw [joinPartnerFun_zero idx P₁ P₂ h0, joinPartnerFun_mid idx P₁ P₂ rfl]
      exact Fin.ext h0.symm
    · by_cases h1 : x.val < 2 * idx.val + 1
      · rw [joinPartnerFun_left idx P₁ P₂ h0 h1]
        set y := P₁.partner ⟨x.val - 1, by omega⟩
        rw [joinPartnerFun_left idx P₁ P₂ (show y.val + 1 ≠ 0 by omega)
          (show y.val + 1 < 2 * idx.val + 1 by have := y.isLt; omega)]
        have harg : (⟨y.val + 1 - 1, by have := y.isLt; omega⟩ : Fin (2 * idx.val)) = y :=
          Fin.ext (by simp)
        ext; dsimp only; rw [harg, P₁.hInvol]; dsimp; omega
      · by_cases h2 : x.val = 2 * idx.val + 1
        · rw [joinPartnerFun_mid idx P₁ P₂ h2, joinPartnerFun_zero idx P₁ P₂ rfl]
          exact Fin.ext h2.symm
        · have hgt : 2 * idx.val + 1 < x.val := by omega
          rw [joinPartnerFun_right idx P₁ P₂ hgt]
          set y := P₂.partner ⟨x.val - (2 * idx.val + 2), by omega⟩
          rw [joinPartnerFun_right idx P₁ P₂ (show 2 * idx.val + 1 < 2 * idx.val + 2 + y.val by omega)]
          have harg : (⟨2 * idx.val + 2 + y.val - (2 * idx.val + 2), by have := y.isLt; omega⟩ :
              Fin (2 * (k - idx.val))) = y := Fin.ext (by dsimp; omega)
          ext; dsimp only; rw [harg, P₂.hInvol]; dsimp; omega
  hNoFix x h := by
    have hval := congrArg Fin.val h
    by_cases h0 : x.val = 0
    · rw [joinPartnerFun_zero idx P₁ P₂ h0] at hval; dsimp at hval; omega
    · by_cases h1 : x.val < 2 * idx.val + 1
      · rw [joinPartnerFun_left idx P₁ P₂ h0 h1] at hval; dsimp at hval
        exact P₁.hNoFix ⟨x.val - 1, by omega⟩ (Fin.ext (by dsimp; omega))
      · by_cases h2 : x.val = 2 * idx.val + 1
        · rw [joinPartnerFun_mid idx P₁ P₂ h2] at hval; dsimp at hval; omega
        · have hgt : 2 * idx.val + 1 < x.val := by omega
          rw [joinPartnerFun_right idx P₁ P₂ hgt] at hval; dsimp at hval
          exact P₂.hNoFix ⟨x.val - (2 * idx.val + 2), by omega⟩ (Fin.ext (by dsimp; omega))
  hNoncross x y hxy hypx := by
    have hxy' : x.val < y.val := hxy
    by_cases hx0 : x.val = 0
    · rw [joinPartnerFun_zero idx P₁ P₂ hx0] at hypx ⊢
      have hy_lt : y.val < 2 * idx.val + 1 := hypx
      rw [joinPartnerFun_left idx P₁ P₂ (by omega) hy_lt]
      have := (P₁.partner ⟨y.val - 1, by omega⟩).isLt
      show (P₁.partner ⟨y.val - 1, by omega⟩).val + 1 < 2 * idx.val + 1
      omega
    · by_cases hx1 : x.val < 2 * idx.val + 1
      · rw [joinPartnerFun_left idx P₁ P₂ hx0 hx1] at hypx ⊢
        have hy_lt_px : y.val < (P₁.partner ⟨x.val - 1, by omega⟩).val + 1 := hypx
        have hpx_lt := (P₁.partner ⟨x.val - 1, by omega⟩).isLt
        rw [joinPartnerFun_left idx P₁ P₂ (by omega) (by omega)]
        have hnc : (P₁.partner ⟨y.val - 1, by omega⟩).val <
            (P₁.partner ⟨x.val - 1, by omega⟩).val :=
          P₁.hNoncross ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩
            (show x.val - 1 < y.val - 1 by omega)
            (show y.val - 1 < (P₁.partner ⟨x.val - 1, by omega⟩).val by omega)
        show (P₁.partner ⟨y.val - 1, by omega⟩).val + 1 <
          (P₁.partner ⟨x.val - 1, by omega⟩).val + 1
        omega
      · by_cases hx2 : x.val = 2 * idx.val + 1
        · rw [joinPartnerFun_mid idx P₁ P₂ hx2] at hypx
          have : y.val < 0 := hypx
          omega
        · have hxgt : 2 * idx.val + 1 < x.val := by omega
          rw [joinPartnerFun_right idx P₁ P₂ hxgt] at hypx ⊢
          rw [joinPartnerFun_right idx P₁ P₂ (by omega)]
          have hy_lt_px : y.val < 2 * idx.val + 2 +
              (P₂.partner ⟨x.val - (2 * idx.val + 2), by omega⟩).val := hypx
          have hnc : (P₂.partner ⟨y.val - (2 * idx.val + 2), by omega⟩).val <
              (P₂.partner ⟨x.val - (2 * idx.val + 2), by omega⟩).val :=
            P₂.hNoncross ⟨x.val - (2 * idx.val + 2), by omega⟩
              ⟨y.val - (2 * idx.val + 2), by omega⟩
              (show x.val - (2 * idx.val + 2) < y.val - (2 * idx.val + 2) by omega)
              (show y.val - (2 * idx.val + 2) <
                (P₂.partner ⟨x.val - (2 * idx.val + 2), by omega⟩).val by omega)
          show 2 * idx.val + 2 + (P₂.partner ⟨y.val - (2 * idx.val + 2), by omega⟩).val <
            2 * idx.val + 2 + (P₂.partner ⟨x.val - (2 * idx.val + 2), by omega⟩).val
          omega

private lemma sigma_pair_heq {k : ℕ} {i₁ i₂ : Fin (k + 1)} (h : i₁ = i₂)
    (a : NoncrossingPairing i₁.val × NoncrossingPairing (k - i₁.val))
    (b : NoncrossingPairing i₂.val × NoncrossingPairing (k - i₂.val))
    (h1 : ∀ x : Fin (2 * i₁.val), (a.1.partner x).val = (b.1.partner ⟨x.val, by rw [← h]; exact x.isLt⟩).val)
    (h2 : ∀ y : Fin (2 * (k - i₁.val)), (a.2.partner y).val = (b.2.partner ⟨y.val, by rw [← h]; exact y.isLt⟩).val) :
    HEq a b := by
  subst h
  rw [heq_iff_eq]
  exact Prod.ext (NoncrossingPairing.ext (funext fun x => Fin.ext (h1 x)))
    (NoncrossingPairing.ext (funext fun y => Fin.ext (h2 y)))

private noncomputable def splitNoncrossingPairing {k : ℕ} (P : NoncrossingPairing (k + 1)) :
    Σ i : Fin (k + 1), NoncrossingPairing i.val × NoncrossingPairing (k - i.val) := by
  let idx : Fin (k + 1) := (partner_zero_odd P).choose
  let z : Fin (2 * (k + 1)) := ⟨0, by omega⟩
  let r : Fin (2 * (k + 1)) := P.partner z
  have hr_val : r.val = 2 * idx.val + 1 := (partner_zero_odd P).choose_spec
  have hrz : P.partner z = r := rfl
  have hz_lt_r : z < r := by show 0 < r.val; omega
  let P₁ : NoncrossingPairing idx.val :=
    { partner := fun a =>
        let x : Fin (2 * (k + 1)) := ⟨a.val + 1, by omega⟩
        have hbx := partner_between_lt P hrz hz_lt_r
          (show z < x by show 0 < a.val + 1; omega)
          (show x < r by show a.val + 1 < r.val; omega)
        ⟨(P.partner x).val - 1, by
          have h1 : 0 < (P.partner x).val := hbx.1
          have h2 : (P.partner x).val < r.val := hbx.2
          omega⟩
      hInvol := fun a => by
        let x : Fin (2 * (k + 1)) := ⟨a.val + 1, by omega⟩
        have hbx := partner_between_lt P hrz hz_lt_r
          (show z < x by show 0 < a.val + 1; omega)
          (show x < r by show a.val + 1 < r.val; omega)
        have hpos : 0 < (P.partner x).val := hbx.1
        have hlt_r : (P.partner x).val < r.val := hbx.2
        have harg : (⟨(P.partner x).val - 1 + 1, by omega⟩ : Fin (2 * (k + 1))) = P.partner x :=
          Fin.ext (by dsimp; omega)
        ext
        change (P.partner ⟨(P.partner x).val - 1 + 1, _⟩).val - 1 = a.val
        rw [harg, P.hInvol x]; simp [x]
      hNoFix := fun a h => by
        let x : Fin (2 * (k + 1)) := ⟨a.val + 1, by omega⟩
        have hbx := partner_between_lt P hrz hz_lt_r
          (show z < x by show 0 < a.val + 1; omega)
          (show x < r by show a.val + 1 < r.val; omega)
        have hpos : 0 < (P.partner x).val := hbx.1
        have hval : (P.partner x).val - 1 = a.val := congrArg Fin.val h
        exact P.hNoFix x (Fin.ext (by show (P.partner x).val = a.val + 1; omega))
      hNoncross := fun a b hab hba => by
        let xa : Fin (2 * (k + 1)) := ⟨a.val + 1, by omega⟩
        let xb : Fin (2 * (k + 1)) := ⟨b.val + 1, by omega⟩
        have hbxa := partner_between_lt P hrz hz_lt_r
          (show z < xa by show 0 < a.val + 1; omega)
          (show xa < r by show a.val + 1 < r.val; omega)
        have hbxb := partner_between_lt P hrz hz_lt_r
          (show z < xb by show 0 < b.val + 1; omega)
          (show xb < r by show b.val + 1 < r.val; omega)
        have h1 : xa < xb := by show a.val + 1 < b.val + 1; exact Nat.add_lt_add_right hab 1
        have h2 : xb < P.partner xa := by
          have hba' : b.val < (P.partner xa).val - 1 := hba
          have hposa : 0 < (P.partner xa).val := hbxa.1
          show b.val + 1 < (P.partner xa).val; omega
        have hnc : (P.partner xb).val < (P.partner xa).val := P.hNoncross xa xb h1 h2
        have hposb : 0 < (P.partner xb).val := hbxb.1
        have hposa : 0 < (P.partner xa).val := hbxa.1
        show (P.partner xb).val - 1 < (P.partner xa).val - 1
        omega }
  let P₂ : NoncrossingPairing (k - idx.val) :=
    { partner := fun b =>
        let x : Fin (2 * (k + 1)) := ⟨2 * idx.val + 2 + b.val, by omega⟩
        have hgt : r.val < (P.partner x).val :=
          partner_gt_of_gt_zero P (show r < x by show r.val < 2 * idx.val + 2 + b.val; omega)
        ⟨(P.partner x).val - (2 * idx.val + 2), by have := (P.partner x).isLt; omega⟩
      hInvol := fun b => by
        let x : Fin (2 * (k + 1)) := ⟨2 * idx.val + 2 + b.val, by omega⟩
        have hgt : r.val < (P.partner x).val :=
          partner_gt_of_gt_zero P (show r < x by show r.val < 2 * idx.val + 2 + b.val; omega)
        have hlt_x := (P.partner x).isLt
        have harg : (⟨2 * idx.val + 2 + ((P.partner x).val - (2 * idx.val + 2)), by omega⟩ :
            Fin (2 * (k + 1))) = P.partner x := Fin.ext (by dsimp; omega)
        ext
        change (P.partner ⟨2 * idx.val + 2 + ((P.partner x).val - (2 * idx.val + 2)), _⟩).val -
          (2 * idx.val + 2) = b.val
        rw [harg, P.hInvol x]; dsimp [x]; omega
      hNoFix := fun b h => by
        let x : Fin (2 * (k + 1)) := ⟨2 * idx.val + 2 + b.val, by omega⟩
        have hgt : r.val < (P.partner x).val :=
          partner_gt_of_gt_zero P (show r < x by show r.val < 2 * idx.val + 2 + b.val; omega)
        have hval : (P.partner x).val - (2 * idx.val + 2) = b.val := congrArg Fin.val h
        exact P.hNoFix x (Fin.ext (by show (P.partner x).val = 2 * idx.val + 2 + b.val; omega))
      hNoncross := fun a b hab hba => by
        let xa : Fin (2 * (k + 1)) := ⟨2 * idx.val + 2 + a.val, by omega⟩
        let xb : Fin (2 * (k + 1)) := ⟨2 * idx.val + 2 + b.val, by omega⟩
        have hgta : r.val < (P.partner xa).val :=
          partner_gt_of_gt_zero P (show r < xa by show r.val < 2 * idx.val + 2 + a.val; omega)
        have hgtb : r.val < (P.partner xb).val :=
          partner_gt_of_gt_zero P (show r < xb by show r.val < 2 * idx.val + 2 + b.val; omega)
        have h1 : xa < xb := by show 2 * idx.val + 2 + a.val < 2 * idx.val + 2 + b.val; omega
        have h2 : xb < P.partner xa := by
          have hba' : b.val < (P.partner xa).val - (2 * idx.val + 2) := hba
          show 2 * idx.val + 2 + b.val < (P.partner xa).val; omega
        have hnc : (P.partner xb).val < (P.partner xa).val := P.hNoncross xa xb h1 h2
        show (P.partner xb).val - (2 * idx.val + 2) < (P.partner xa).val - (2 * idx.val + 2)
        omega }
  exact ⟨idx, (P₁, P₂)⟩

private noncomputable def noncrossingPairingSuccEquiv (k : ℕ) :
    NoncrossingPairing (k + 1) ≃
      Σ i : Fin (k + 1), NoncrossingPairing i.val × NoncrossingPairing (k - i.val) where
  toFun := splitNoncrossingPairing
  invFun := fun ⟨idx, (P₁, P₂)⟩ => joinNoncrossingPairing idx P₁ P₂
  left_inv P := by
    let idx : Fin (k + 1) := (partner_zero_odd P).choose
    let z : Fin (2 * (k + 1)) := ⟨0, by omega⟩
    let r : Fin (2 * (k + 1)) := P.partner z
    have hr_val : r.val = 2 * idx.val + 1 := (partner_zero_odd P).choose_spec
    have hz_lt_r : z < r := by show 0 < r.val; omega
    apply NoncrossingPairing.ext
    funext x
    let Q₁ := (splitNoncrossingPairing P).2.1
    let Q₂ := (splitNoncrossingPairing P).2.2
    change joinPartnerFun idx Q₁ Q₂ x = P.partner x
    by_cases hx0 : x.val = 0
    · rw [joinPartnerFun_zero idx Q₁ Q₂ hx0]
      have hx_eq : x = z := Fin.ext hx0
      rw [hx_eq]
      exact Fin.ext (by show 2 * idx.val + 1 = r.val; omega)
    · by_cases hx1 : x.val < 2 * idx.val + 1
      · rw [joinPartnerFun_left idx Q₁ Q₂ hx0 hx1]
        have hbx := partner_between_lt P (rfl : P.partner z = r) hz_lt_r
          (show z < x by show 0 < x.val; omega)
          (show x < r by show x.val < r.val; omega)
        have hpos : 0 < (P.partner x).val := hbx.1
        have harg : (⟨x.val - 1 + 1, by omega⟩ : Fin (2 * (k + 1))) = x := Fin.ext (by dsimp; omega)
        ext
        change ((P.partner ⟨x.val - 1 + 1, _⟩).val - 1) + 1 = (P.partner x).val
        rw [harg]
        omega
      · by_cases hx2 : x.val = 2 * idx.val + 1
        · rw [joinPartnerFun_mid idx Q₁ Q₂ hx2]
          have hxr : x = P.partner z := Fin.ext (by omega)
          rw [hxr, P.hInvol z]
        · have hxgt : 2 * idx.val + 1 < x.val := by omega
          rw [joinPartnerFun_right idx Q₁ Q₂ hxgt]
          have hgt : r.val < (P.partner x).val :=
            partner_gt_of_gt_zero P (show r < x by show r.val < x.val; omega)
          have harg : (⟨2 * idx.val + 2 + (x.val - (2 * idx.val + 2)), by omega⟩ :
              Fin (2 * (k + 1))) = x := Fin.ext (by dsimp; omega)
          ext
          change 2 * idx.val + 2 + ((P.partner ⟨2 * idx.val + 2 + (x.val - (2 * idx.val + 2)), _⟩).val -
            (2 * idx.val + 2)) = (P.partner x).val
          rw [harg]
          omega
  right_inv := fun ⟨idx, (P₁, P₂)⟩ => by
    let Q := joinNoncrossingPairing idx P₁ P₂
    have hQ0 : (Q.partner ⟨0, by omega⟩).val = 2 * idx.val + 1 := by
      show (joinPartnerFun idx P₁ P₂ ⟨0, by omega⟩).val = 2 * idx.val + 1
      rw [joinPartnerFun_zero idx P₁ P₂ rfl]
    have hidx_eq : (partner_zero_odd Q).choose = idx := by
      have hspec := (partner_zero_odd Q).choose_spec
      ext; omega
    have hval : (partner_zero_odd Q).choose.val = idx.val := congrArg Fin.val hidx_eq
    refine Sigma.ext hidx_eq ?_
    refine sigma_pair_heq hidx_eq _ (P₁, P₂) ?_ ?_
    · intro x
      change (joinPartnerFun idx P₁ P₂ ⟨x.val + 1, _⟩).val - 1 =
        (P₁.partner ⟨x.val, by rw [← hidx_eq]; exact x.isLt⟩).val
      have hlt : x.val + 1 < 2 * idx.val + 1 := by have := x.isLt; omega
      rw [joinPartnerFun_left idx P₁ P₂ (show x.val + 1 ≠ 0 by omega) hlt]
      have hfin : (⟨x.val + 1 - 1, by omega⟩ : Fin (2 * idx.val)) =
          ⟨x.val, by rw [← hidx_eq]; exact x.isLt⟩ := Fin.ext (by simp)
      have hpeq := congrArg (fun a => (P₁.partner a).val) hfin
      dsimp only
      omega
    · intro y
      set off := 2 * (partner_zero_odd Q).choose.val + 2
      have hoff : off = 2 * idx.val + 2 := by omega
      change (joinPartnerFun idx P₁ P₂ ⟨off + y.val, _⟩).val - off =
        (P₂.partner ⟨y.val, by rw [← hidx_eq]; exact y.isLt⟩).val
      rw [joinPartnerFun_right idx P₁ P₂ (show 2 * idx.val + 1 < off + y.val by omega)]
      have hfin : (⟨off + y.val - (2 * idx.val + 2), by have := y.isLt; omega⟩ :
          Fin (2 * (k - idx.val))) =
          ⟨y.val, by rw [← hidx_eq]; exact y.isLt⟩ := Fin.ext (by dsimp; omega)
      have hpeq := congrArg (fun a => (P₂.partner a).val) hfin
      dsimp only
      omega

theorem noncrossingPairing_card_eq_catalan (m : ℕ) :
    Nat.card (NoncrossingPairing m) = catalan m := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      rw [catalan_zero]
      have : Unique (NoncrossingPairing 0) :=
        { default :=
            { partner := fun x => Fin.elim0 x
              hInvol := fun x => Fin.elim0 x
              hNoFix := fun x => Fin.elim0 x
              hNoncross := fun x => Fin.elim0 x }
          uniq := fun P => NoncrossingPairing.ext (funext fun x => Fin.elim0 x) }
      exact Nat.card_unique
    | succ k =>
      have : ∀ n, Fintype (NoncrossingPairing n) := fun n => Fintype.ofFinite _
      rw [Nat.card_congr (noncrossingPairingSuccEquiv k), Nat.card_eq_fintype_card,
        Fintype.card_sigma, catalan_succ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ih i.val (by omega), ih (k - i.val) (by omega)]

theorem noncrossingPairing_card_eq_sl2InvMultiplicity (m : ℕ) :
    Nat.card (NoncrossingPairing m) = sl2InvMultiplicity m := by
  rw [noncrossingPairing_card_eq_catalan]
  have h1 : (m + 1) * catalan m = Nat.choose (2 * m) m := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  have h2 : (m + 1) * sl2InvMultiplicity m = Nat.choose (2 * m) m :=
    (theorem_3_6_catalan_sl2_invariants m).1
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) (h1.trans h2.symm)

/-! ### Part 2: Unconditional `Module.finrank ℚ (sl2TensorInvSubspace m) ≤ sl2InvMultiplicity m` -/

private def count0 {n : ℕ} (w : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i => w i = 0)).card

private def count1 {n : ℕ} (w : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i => w i = 1)).card

private lemma count0_add_count1 {n : ℕ} (w : Fin n → Fin 2) :
    count0 w + count1 w = n := by
  unfold count0 count1
  have hdisj : Disjoint (Finset.univ.filter (fun i => w i = 0))
      (Finset.univ.filter (fun i => w i = 1)) := by
    rw [Finset.disjoint_filter]
    intro i _ h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hunion : Finset.univ.filter (fun i => w i = 0) ∪
      Finset.univ.filter (fun i => w i = 1) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fin2_eq_zero_or_one (w i)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]

private lemma sl2_inv_weight_zero {m : ℕ} {T : (Fin (2 * m) → Fin 2) → ℚ}
    (hT : T ∈ sl2TensorInvSubspace m) {w : Fin (2 * m) → Fin 2} (hw : count0 w ≠ m) :
    T w = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := !![(2 : ℚ), 0; 0, (2 : ℚ)⁻¹]
  have hdet : A.det = 1 := by
    rw [Matrix.det_fin_two]; norm_num [A]
  have hinv := congrFun (hT A hdet) w
  unfold sl2TensorAct at hinv
  have honly : (∑ u : Fin (2 * m) → Fin 2, (∏ i : Fin (2 * m), A (u i) (w i)) * T u) =
      (∏ i : Fin (2 * m), A (w i) (w i)) * T w := by
    rw [Finset.sum_eq_single w]
    · intro u _ huw
      have hex : ∃ i : Fin (2 * m), u i ≠ w i := by
        by_contra hall; apply huw; funext i; by_contra hi; exact hall ⟨i, hi⟩
      rcases hex with ⟨i, hi⟩
      have hA0 : A (u i) (w i) = 0 := by
        rcases fin2_eq_zero_or_one (u i) with hu | hu <;>
          rcases fin2_eq_zero_or_one (w i) with hw' | hw' <;>
          simp [A, hu, hw'] at hi ⊢
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hA0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ w) h
  rw [honly] at hinv
  have hprod : (∏ i : Fin (2 * m), A (w i) (w i)) =
      (2 : ℚ) ^ (count0 w) * ((2 : ℚ)⁻¹) ^ (count1 w) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (2 * m) => w i = 0)]
    have h0 : (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => w i = 0), A (w i) (w i)) =
        (2 : ℚ) ^ (count0 w) := by
      have : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => w i = 0), A (w i) (w i) = 2 := by
        intro i hi; have hw0 : w i = 0 := (Finset.mem_filter.mp hi).2; simp [A, hw0]
      rw [Finset.prod_congr rfl this, Finset.prod_const]; rfl
    have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => ¬ w i = 0), A (w i) (w i)) =
        ((2 : ℚ)⁻¹) ^ (count1 w) := by
      have hfilt : Finset.univ.filter (fun i : Fin (2 * m) => ¬ w i = 0) =
          Finset.univ.filter (fun i : Fin (2 * m) => w i = 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases fin2_eq_zero_or_one (w i) with h | h <;> simp [h]
      rw [hfilt]
      have : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => w i = 1), A (w i) (w i) = (2 : ℚ)⁻¹ := by
        intro i hi; have hw1 : w i = 1 := (Finset.mem_filter.mp hi).2; simp [A, hw1]
      rw [Finset.prod_congr rfl this, Finset.prod_const]; rfl
    rw [h0, h1]
  rw [hprod] at hinv
  have hmul := congrArg (fun x => (2 : ℚ) ^ (count1 w) * x) hinv
  have hsimp : (2 : ℚ) ^ (count1 w) * ((2 : ℚ) ^ (count0 w) * ((2 : ℚ)⁻¹) ^ (count1 w) * T w) =
      (2 : ℚ) ^ (count0 w) * T w := by
    have hinv2 : (2 : ℚ) ^ (count1 w) * ((2 : ℚ)⁻¹) ^ (count1 w) = 1 := by
      rw [← mul_pow]; norm_num
    calc (2 : ℚ) ^ (count1 w) * ((2 : ℚ) ^ (count0 w) * ((2 : ℚ)⁻¹) ^ (count1 w) * T w)
        = (2 : ℚ) ^ (count0 w) * ((2 : ℚ) ^ (count1 w) * ((2 : ℚ)⁻¹) ^ (count1 w)) * T w := by ring
      _ = (2 : ℚ) ^ (count0 w) * T w := by rw [hinv2, mul_one]
  rw [hsimp] at hmul
  have hdiff : ((2 : ℚ) ^ (count0 w) - (2 : ℚ) ^ (count1 w)) * T w = 0 := by linarith
  have hne_exp : count0 w ≠ count1 w := by have := count0_add_count1 w; omega
  have hne_pow : (2 : ℚ) ^ (count0 w) ≠ (2 : ℚ) ^ (count1 w) := by
    intro heq
    exact hne_exp ((pow_right_strictMono₀ (a := (2 : ℚ)) (by norm_num)).injective heq)
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne_pow)

private def opD {n : ℕ} : ((Fin n → Fin 2) → ℚ) →ₗ[ℚ] ((Fin n → Fin 2) → ℚ) where
  toFun f w := ∑ i : Fin n, if w i = 1 then f (Function.update w i 0) else 0
  map_add' f g := by
    funext w
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  map_smul' r f := by
    funext w
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

private def opU {n : ℕ} : ((Fin n → Fin 2) → ℚ) →ₗ[ℚ] ((Fin n → Fin 2) → ℚ) where
  toFun f u := ∑ i : Fin n, if u i = 0 then f (Function.update u i 1) else 0
  map_add' f g := by
    funext u
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  map_smul' r f := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

private lemma count0_update_zero {n : ℕ} (w : Fin n → Fin 2) {i : Fin n} (hi : w i = 1) :
    count0 (Function.update w i 0) = count0 w + 1 := by
  unfold count0
  have heq : Finset.univ.filter (fun j => Function.update w i 0 j = 0) =
      insert i (Finset.univ.filter (fun j => w j = 0)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  have hnot : i ∉ Finset.univ.filter (fun j => w j = 0) := by simp [hi]
  rw [heq, Finset.card_insert_of_notMem hnot]

private lemma count0_update_one {n : ℕ} (u : Fin n → Fin 2) {i : Fin n} (hi : u i = 0) :
    count0 (Function.update u i 1) + 1 = count0 u := by
  have h := count0_update_zero (Function.update u i 1) (i := i) (by simp)
  have hback : Function.update (Function.update u i 1) i 0 = u := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [Function.update_of_ne hji]
  rw [hback] at h
  exact h.symm

private lemma sl2_inv_ker_D {m : ℕ} (hm : 1 ≤ m) {T : (Fin (2 * m) → Fin 2) → ℚ}
    (hT : T ∈ sl2TensorInvSubspace m) {w : Fin (2 * m) → Fin 2} (hw : count0 w = m - 1) :
    opD T w = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := !![(1 : ℚ), 1; 0, 1]
  have hdet : A.det = 1 := by
    rw [Matrix.det_fin_two]; norm_num [A]
  have hinv := congrFun (hT A hdet) w
  have hTw : T w = 0 := sl2_inv_weight_zero hT (by omega)
  rw [hTw] at hinv
  unfold sl2TensorAct at hinv
  let S1 : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => w i = 1)
  let Img : Finset (Fin (2 * m) → Fin 2) := S1.image (fun i => Function.update w i 0)
  have hsub : (∑ u : Fin (2 * m) → Fin 2, (∏ i : Fin (2 * m), A (u i) (w i)) * T u) =
      ∑ u ∈ Img, (∏ i : Fin (2 * m), A (u i) (w i)) * T u := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu_not => ?_
    by_cases hbad : ∃ i : Fin (2 * m), w i = 0 ∧ u i = 1
    · rcases hbad with ⟨i, hwi, hui⟩
      have hA0 : A (u i) (w i) = 0 := by simp [A, hwi, hui]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hA0, zero_mul]
    · push Not at hbad
      let D := Finset.univ.filter (fun i => w i = 1 ∧ u i = 0)
      have hunion : Finset.univ.filter (fun i => u i = 0) =
          Finset.univ.filter (fun i => w i = 0) ∪ D := by
        ext i
        simp only [D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hui
          rcases fin2_eq_zero_or_one (w i) with hwi | hwi
          · left; exact hwi
          · right; exact ⟨hwi, hui⟩
        · rintro (hwi | ⟨_, hui⟩)
          · have hne1 : u i ≠ 1 := hbad i hwi
            rcases fin2_eq_zero_or_one (u i) with hu0 | hu1
            · exact hu0
            · exact absurd hu1 hne1
          · exact hui
      have hdisj : Disjoint (Finset.univ.filter (fun i => w i = 0)) D := by
        rw [Finset.disjoint_filter]
        intro i _ h0 h1
        rw [h0] at h1
        exact absurd h1.1 (by decide)
      have hcnt : count0 u = count0 w + D.card := by
        unfold count0
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hDne1 : D.card ≠ 1 := by
        intro hcard1
        obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcard1
        have hi_mem : i ∈ D := by rw [hi_eq]; simp
        have hi_prop : w i = 1 ∧ u i = 0 := (Finset.mem_filter.mp hi_mem).2
        have hu_eq : u = Function.update w i 0 := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [hi_prop.2]
          · rw [Function.update_of_ne hji]
            rcases fin2_eq_zero_or_one (w j) with hwj | hwj
            · have hne1 : u j ≠ 1 := hbad j hwj
              rcases fin2_eq_zero_or_one (u j) with hu0 | hu1
              · rw [hu0, hwj]
              · exact absurd hu1 hne1
            · rcases fin2_eq_zero_or_one (u j) with hu0 | hu1
              · have hjD : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwj, hu0⟩
                rw [hi_eq, Finset.mem_singleton] at hjD
                exact absurd hjD hji
              · rw [hu1, hwj]
        apply hu_not
        rw [hu_eq]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_prop.1⟩, rfl⟩
      have hTu0 : T u = 0 := sl2_inv_weight_zero hT (by omega)
      rw [hTu0, mul_zero]
  rw [hsub] at hinv
  have hinj : Set.InjOn (fun i : Fin (2 * m) => Function.update w i 0) (S1 : Set (Fin (2 * m))) := by
    intro i hi j hj hij
    have hi1 : w i = 1 := (Finset.mem_filter.mp hi).2
    by_contra hne
    have hev := congrFun hij i
    simp only [Function.update_self, Function.update_of_ne hne, hi1] at hev
    exact absurd hev (by decide)
  rw [Finset.sum_image hinj] at hinv
  have hterm : ∀ i ∈ S1,
      (∏ j : Fin (2 * m), A (Function.update w i 0 j) (w j)) * T (Function.update w i 0) =
      T (Function.update w i 0) := by
    intro i hi
    have hprod1 : (∏ j : Fin (2 * m), A (Function.update w i 0 j) (w j)) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      by_cases hji : j = i
      · subst hji
        have hi1 : w j = 1 := (Finset.mem_filter.mp hi).2
        simp [A, hi1]
      · rw [Function.update_of_ne hji]
        rcases fin2_eq_zero_or_one (w j) with h | h <;> simp [A, h]
    rw [hprod1, one_mul]
  rw [Finset.sum_congr rfl hterm] at hinv
  unfold opD
  simp only [LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_filter]
  exact hinv

private lemma opD_opU_adjoint {n : ℕ} (f g : (Fin n → Fin 2) → ℚ) :
    (∑ w : Fin n → Fin 2, opD f w * g w) = ∑ u : Fin n → Fin 2, f u * opU g u := by
  unfold opD opU
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlhs : (∑ w : Fin n → Fin 2, (if w i = 1 then f (Function.update w i 0) else 0) * g w) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 2 => w i = 1),
        f (Function.update w i 0) * g w := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
  have hrhs : (∑ u : Fin n → Fin 2, f u * if u i = 0 then g (Function.update u i 1) else 0) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin 2 => u i = 0),
        f u * g (Function.update u i 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  rw [hlhs, hrhs]
  refine Finset.sum_nbij' (fun w => Function.update w i 0) (fun u => Function.update u i 1)
    ?_ ?_ ?_ ?_ ?_
  · intro w _; simp
  · intro u _; simp
  · intro w hw
    have hw1 : w i = 1 := (Finset.mem_filter.mp hw).2
    funext j
    by_cases hji : j = i
    · subst hji; simp [hw1]
    · simp [Function.update_of_ne hji]
  · intro u hu
    have hu0 : u i = 0 := (Finset.mem_filter.mp hu).2
    funext j
    by_cases hji : j = i
    · subst hji; simp [hu0]
    · simp [Function.update_of_ne hji]
  · intro w hw
    have hw1 : w i = 1 := (Finset.mem_filter.mp hw).2
    have hback : Function.update (Function.update w i 0) i 1 = w := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [hw1]
      · simp [Function.update_of_ne hji]
    rw [hback]

private lemma opD_opU_comm {n : ℕ} (f : (Fin n → Fin 2) → ℚ) (w : Fin n → Fin 2) :
    opD (opU f) w - opU (opD f) w = ((count1 w : ℚ) - (count0 w : ℚ)) * f w := by
  let S0 : Finset (Fin n) := Finset.univ.filter (fun i => w i = 0)
  let S1 : Finset (Fin n) := Finset.univ.filter (fun i => w i = 1)
  have hDU : opD (opU f) w = (count1 w : ℚ) * f w +
      ∑ i ∈ S1, ∑ j ∈ S0, f (Function.update (Function.update w i 0) j 1) := by
    unfold opD opU
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_filter]
    have hstep : ∀ i ∈ S1,
        (∑ j ∈ Finset.univ.filter (fun j => Function.update w i 0 j = 0),
          f (Function.update (Function.update w i 0) j 1)) =
        f w + ∑ j ∈ S0, f (Function.update (Function.update w i 0) j 1) := by
      intro i hi
      have hi1 : w i = 1 := (Finset.mem_filter.mp hi).2
      have hfilt : Finset.univ.filter (fun j => Function.update w i 0 j = 0) = insert i S0 := by
        ext j
        simp only [S0, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
        by_cases hji : j = i
        · subst hji; simp [hi1]
        · simp [hji]
      have hnot : i ∉ S0 := by simp [S0, hi1]
      have hback : Function.update (Function.update w i 0) i 1 = w := by
        funext k
        by_cases hki : k = i
        · subst hki; simp [hi1]
        · simp [Function.update_of_ne hki]
      rw [hfilt, Finset.sum_insert hnot, hback]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hUD : opU (opD f) w = (count0 w : ℚ) * f w +
      ∑ j ∈ S0, ∑ i ∈ S1, f (Function.update (Function.update w j 1) i 0) := by
    unfold opD opU
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_filter]
    have hstep : ∀ j ∈ S0,
        (∑ i ∈ Finset.univ.filter (fun i => Function.update w j 1 i = 1),
          f (Function.update (Function.update w j 1) i 0)) =
        f w + ∑ i ∈ S1, f (Function.update (Function.update w j 1) i 0) := by
      intro j hj
      have hj0 : w j = 0 := (Finset.mem_filter.mp hj).2
      have hfilt : Finset.univ.filter (fun i => Function.update w j 1 i = 1) = insert j S1 := by
        ext i
        simp only [S1, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
        by_cases hij : i = j
        · subst hij; simp [hj0]
        · simp [hij]
      have hnot : j ∉ S1 := by simp [S1, hj0]
      have hback : Function.update (Function.update w j 1) j 0 = w := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [hj0]
        · simp [Function.update_of_ne hkj]
      rw [hfilt, Finset.sum_insert hnot, hback]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hcross : (∑ j ∈ S0, ∑ i ∈ S1, f (Function.update (Function.update w j 1) i 0)) =
      ∑ i ∈ S1, ∑ j ∈ S0, f (Function.update (Function.update w i 0) j 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ i := by
      intro h; subst h
      have h0 : w j = 0 := (Finset.mem_filter.mp hj).2
      have h1 : w j = 1 := (Finset.mem_filter.mp hi).2
      rw [h0] at h1; exact absurd h1 (by decide)
    rw [Function.update_comm hne]
  rw [hDU, hUD, hcross]
  ring

private lemma card_count0_eq_choose (n r : ℕ) :
    Fintype.card {w : Fin n → Fin 2 // count0 w = r} = Nat.choose n r := by
  have heq : {w : Fin n → Fin 2 // count0 w = r} ≃ {s : Finset (Fin n) // s.card = r} :=
    { toFun := fun w => ⟨Finset.univ.filter (fun i => w.1 i = 0), w.2⟩
      invFun := fun s => ⟨fun i => if i ∈ s.1 then 0 else 1, by
        unfold count0
        have : Finset.univ.filter (fun i => (if i ∈ s.1 then (0 : Fin 2) else 1) = 0) = s.1 := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ s.1 <;> simp [hi]
        rw [this, s.2]⟩
      left_inv := fun w => by
        ext i
        dsimp only
        rcases fin2_eq_zero_or_one (w.1 i) with h0 | h1
        · simp [h0]
        · simp [h1]
      right_inv := fun s => by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ s.1 <;> simp [hi] }
  rw [Fintype.card_congr heq]
  have hpow : Fintype.card {s : Finset (Fin n) // s.card = r} =
      (Finset.powersetCard r (Finset.univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hpow, Finset.card_powersetCard, Finset.card_fin]

theorem finrank_sl2TensorInvSubspace_le (m : ℕ) :
    Module.finrank ℚ (sl2TensorInvSubspace m) ≤ sl2InvMultiplicity m := by
  cases m with
  | zero =>
    calc Module.finrank ℚ (sl2TensorInvSubspace 0)
        ≤ Module.finrank ℚ ((Fin (2 * 0) → Fin 2) → ℚ) := Submodule.finrank_le _
      _ = Fintype.card (Fin 0 → Fin 2) := Module.finrank_pi ℚ
      _ = 1 := by simp
      _ = sl2InvMultiplicity 0 := by simp [sl2InvMultiplicity]
  | succ k =>
    let m := k + 1
    let A₀ := {w : Fin (2 * m) → Fin 2 // count0 w = m}
    let A₁ := {w : Fin (2 * m) → Fin 2 // count0 w = m - 1}
    let ext0 : (A₀ → ℚ) →ₗ[ℚ] ((Fin (2 * m) → Fin 2) → ℚ) :=
      { toFun := fun f w => if h : count0 w = m then f ⟨w, h⟩ else 0
        map_add' := fun f g => by funext w; by_cases h : count0 w = m <;> simp [h]
        map_smul' := fun r f => by funext w; by_cases h : count0 w = m <;> simp [h] }
    let ext1 : (A₁ → ℚ) →ₗ[ℚ] ((Fin (2 * m) → Fin 2) → ℚ) :=
      { toFun := fun f w => if h : count0 w = m - 1 then f ⟨w, h⟩ else 0
        map_add' := fun f g => by funext w; by_cases h : count0 w = m - 1 <;> simp [h]
        map_smul' := fun r f => by funext w; by_cases h : count0 w = m - 1 <;> simp [h] }
    let res0 : ((Fin (2 * m) → Fin 2) → ℚ) →ₗ[ℚ] (A₀ → ℚ) :=
      { toFun := fun f u => f u.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let res1 : ((Fin (2 * m) → Fin 2) → ℚ) →ₗ[ℚ] (A₁ → ℚ) :=
      { toFun := fun f w => f w.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let D_res : (A₀ → ℚ) →ₗ[ℚ] (A₁ → ℚ) := res1.comp (opD.comp ext0)
    let U_res : (A₁ → ℚ) →ₗ[ℚ] (A₀ → ℚ) := res0.comp (opU.comp ext1)
    -- Step 1: opU (ext1 g) is supported on A₀
    have hU_supp : ∀ (g : A₁ → ℚ), ext0 (U_res g) = opU (ext1 g) := by
      intro g
      funext u
      change (if h : count0 u = m then opU (ext1 g) u else 0) = opU (ext1 g) u
      by_cases hu : count0 u = m
      · simp [hu]
      · simp only [hu, ↓reduceDIte]
        symm
        unfold opU
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hui : u i = 0
        · simp only [hui, ↓reduceIte]
          have hcnt := count0_update_one u hui
          have hne : count0 (Function.update u i 1) ≠ m - 1 := by omega
          simp [ext1, hne]
        · simp [hui]
    -- Step 2: D_res ∘ U_res is injective (positive-definite inner product + [D, U] = #1 - #0)
    have hDU_inj : Function.Injective (D_res.comp U_res) := by
      rw [injective_iff_map_eq_zero]
      intro g hg
      have h0 : ∑ w : Fin (2 * m) → Fin 2, opD (opU (ext1 g)) w * ext1 g w = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hw : count0 w = m - 1
        · have hgw : opD (opU (ext1 g)) w = 0 := by
            have h1 : (D_res (U_res g)) ⟨w, hw⟩ = 0 := congrFun hg ⟨w, hw⟩
            change opD (ext0 (U_res g)) w = 0 at h1
            rwa [hU_supp g] at h1
          rw [hgw, zero_mul]
        · have hzero : ext1 g w = 0 := by simp [ext1, hw]
          rw [hzero, mul_zero]
      have hcomm : (∑ w : Fin (2 * m) → Fin 2, opD (opU (ext1 g)) w * ext1 g w) =
          (∑ w : Fin (2 * m) → Fin 2, opU (opD (ext1 g)) w * ext1 g w) +
          2 * ∑ w : Fin (2 * m) → Fin 2, (ext1 g w) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hc := opD_opU_comm (ext1 g) w
        by_cases hw : count0 w = m - 1
        · have h1 : count1 w = m + 1 := by have := count0_add_count1 w; omega
          have hdiff : ((count1 w : ℚ) - (count0 w : ℚ)) = 2 := by
            rw [h1, hw]
            have hcast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
            push_cast [hcast]
            ring
          rw [hdiff] at hc
          have hc' := congrArg (· * ext1 g w) hc
          linarith
        · have hzero : ext1 g w = 0 := by simp [ext1, hw]
          simp [hzero]
      have hadj : (∑ w : Fin (2 * m) → Fin 2, opU (opD (ext1 g)) w * ext1 g w) =
          ∑ w : Fin (2 * m) → Fin 2, (opD (ext1 g) w) ^ 2 := by
        have hsym : (∑ w : Fin (2 * m) → Fin 2, opU (opD (ext1 g)) w * ext1 g w) =
            ∑ w : Fin (2 * m) → Fin 2, opD (ext1 g) w * opD (ext1 g) w := by
          calc (∑ w : Fin (2 * m) → Fin 2, opU (opD (ext1 g)) w * ext1 g w)
              = ∑ w : Fin (2 * m) → Fin 2, ext1 g w * opU (opD (ext1 g)) w :=
                Finset.sum_congr rfl fun _ _ => mul_comm _ _
            _ = ∑ w : Fin (2 * m) → Fin 2, opD (ext1 g) w * opD (ext1 g) w :=
                (opD_opU_adjoint (ext1 g) (opD (ext1 g))).symm
        rw [hsym]
        refine Finset.sum_congr rfl fun w _ => (sq _).symm
      rw [hcomm, hadj] at h0
      have hsq1 : 0 ≤ ∑ w : Fin (2 * m) → Fin 2, (opD (ext1 g) w) ^ 2 :=
        Finset.sum_nonneg fun w _ => sq_nonneg _
      have hsq2 : 0 ≤ ∑ w : Fin (2 * m) → Fin 2, (ext1 g w) ^ 2 :=
        Finset.sum_nonneg fun w _ => sq_nonneg _
      have hsum_zero : ∑ w : Fin (2 * m) → Fin 2, (ext1 g w) ^ 2 = 0 := by linarith
      have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg (ext1 g w))).mp hsum_zero
      funext w
      have hsq := hall_zero w.1 (Finset.mem_univ _)
      have he0 : ext1 g w.1 = 0 := sq_eq_zero_iff.mp hsq
      simpa [ext1, w.2] using he0
    -- Step 3: D_res is surjective, so finrank (ker D_res) = choose (2m) m - choose (2m) (m-1)
    have hDU_surj : Function.Surjective (D_res.comp U_res) :=
      LinearMap.surjective_of_injective hDU_inj
    have hD_surj : Function.Surjective D_res := Function.Surjective.of_comp hDU_surj
    have hrange_eq : LinearMap.range D_res = ⊤ := LinearMap.range_eq_top.mpr hD_surj
    have hrn := LinearMap.finrank_range_add_finrank_ker D_res
    rw [hrange_eq, finrank_top, Module.finrank_pi, Module.finrank_pi,
      card_count0_eq_choose (2 * m) (m - 1), card_count0_eq_choose (2 * m) m] at hrn
    -- Step 4: Embed sl2TensorInvSubspace m injectively into ker D_res
    let emb : sl2TensorInvSubspace m →ₗ[ℚ] LinearMap.ker D_res :=
      { toFun := fun T => ⟨res0 T.1, by
          rw [LinearMap.mem_ker]
          funext w
          have hext : ext0 (res0 T.1) = T.1 := by
            funext u
            by_cases hu : count0 u = m
            · simp [ext0, res0, hu]
            · simp [ext0, hu, sl2_inv_weight_zero T.2 hu]
          change opD (ext0 (res0 T.1)) w.1 = 0
          rw [hext]
          exact sl2_inv_ker_D (by omega : 1 ≤ m) T.2 w.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hemb_inj : Function.Injective emb := by
      rw [injective_iff_map_eq_zero]
      intro T hT
      apply Subtype.ext
      funext u
      by_cases hu : count0 u = m
      · have := congrFun (congrArg Subtype.val hT) ⟨u, hu⟩
        exact this
      · exact sl2_inv_weight_zero T.2 hu
    have hle : Module.finrank ℚ (sl2TensorInvSubspace m) ≤ Module.finrank ℚ (LinearMap.ker D_res) :=
      LinearMap.finrank_le_finrank_of_injective hemb_inj
    have hmult : sl2InvMultiplicity m = Nat.choose (2 * m) m - Nat.choose (2 * m) (m - 1) := by
      simp [sl2InvMultiplicity, m]
    change Module.finrank ℚ (sl2TensorInvSubspace m) ≤ sl2InvMultiplicity m
    omega

/-! ### Part 3: Unconditional Exact Dimension and Spanning of `sl2TensorInvSubspace m` -/

theorem finrank_sl2TensorInvSubspace_eq (m : ℕ) :
    Module.finrank ℚ (sl2TensorInvSubspace m) = sl2InvMultiplicity m := by
  have hle := finrank_sl2TensorInvSubspace_le m
  have hge : Nat.card (NoncrossingPairing m) ≤ Module.finrank ℚ (sl2TensorInvSubspace m) := by
    have hLI := (theorem_3_6_catalan_sl2_invariants m).2.2.2.1
    have hMem : ∀ P : NoncrossingPairing m, P.altTensor ∈ sl2TensorInvSubspace m :=
      fun P => (theorem_3_6_catalan_sl2_invariants m).2.2.1 P
    have hSpanLe : Submodule.span ℚ (Set.range (fun P : NoncrossingPairing m => P.altTensor)) ≤
        sl2TensorInvSubspace m := by
      rw [Submodule.span_le]; rintro _ ⟨P, rfl⟩; exact hMem P
    have : Fintype (NoncrossingPairing m) := Fintype.ofFinite _
    have hSpanFin : Module.finrank ℚ
        (Submodule.span ℚ (Set.range (fun P : NoncrossingPairing m => P.altTensor))) =
        Nat.card (NoncrossingPairing m) := by
      rw [finrank_span_eq_card hLI, Nat.card_eq_fintype_card]
    rw [← hSpanFin]
    exact Submodule.finrank_mono hSpanLe
  rw [noncrossingPairing_card_eq_sl2InvMultiplicity] at hge
  omega

theorem span_altTensor_eq_sl2TensorInvSubspace (m : ℕ) :
    Submodule.span ℚ (Set.range (fun P : NoncrossingPairing m => P.altTensor)) =
      sl2TensorInvSubspace m := by
  refine (theorem_3_6_catalan_sl2_invariants m).2.2.2.2 (sl2TensorInvSubspace m)
    (fun P => (theorem_3_6_catalan_sl2_invariants m).2.2.1 P) ?_
  rw [noncrossingPairing_card_eq_sl2InvMultiplicity]
  exact finrank_sl2TensorInvSubspace_le m

theorem theorem_3_6_sl2_invariants_unconditional (m : ℕ) :
    Nat.card (NoncrossingPairing m) = sl2InvMultiplicity m ∧
    Module.finrank ℚ (sl2TensorInvSubspace m) = sl2InvMultiplicity m ∧
    Submodule.span ℚ (Set.range (fun P : NoncrossingPairing m => P.altTensor)) =
      sl2TensorInvSubspace m :=
  ⟨noncrossingPairing_card_eq_sl2InvMultiplicity m,
   finrank_sl2TensorInvSubspace_eq m,
   span_altTensor_eq_sl2TensorInvSubspace m⟩

/-! ### Graded Kunneth-parity + PROVED noncrossing-pairing spanning & descent (Theorem 3.6) -/

private lemma gradedCupFold_mem_algY (C : IsogenyGaloisDescentContext)
    (d₀ : ℕ) : ∀ (p : ℕ) (ys : Fin p → C.H_Y 2) (z : C.H_Y d₀),
    (∀ i, ys i ∈ C.deg2Lefschetz) → z ∈ C.AlgY d₀ →
    gradedCupFold C.cupProd d₀ p ys z ∈ C.AlgY (d₀ + 2 * p)
  | 0, _, z, _, hz => by
    simp only [gradedCupFold]
    exact hz
  | p + 1, ys, z, hys, hz => by
    simp only [gradedCupFold]
    exact C.hAlgCup _ (gradedCupFold_mem_algY C d₀ p (fun i => ys i.castSucc) z
      (fun i => hys i.castSucc) hz) _ (C.hDeg2Alg (hys (Fin.last p)))

private lemma gradedCupMulti_mem_algY (C : IsogenyGaloisDescentContext)
    (d₀ : ℕ) : ∀ (r : ℕ) (qs : Fin r → ℕ)
    (xs : ∀ i : Fin r, C.H_Y (2 * qs i)) (z : C.H_Y d₀),
    (∀ i : Fin r, xs i ∈ C.AlgY (2 * qs i)) → z ∈ C.AlgY d₀ →
    gradedCupMulti C.cupProd d₀ r qs xs z ∈ C.AlgY (gradedCupDeg d₀ r qs)
  | 0, _, _, z, _, hz => by
    simp only [gradedCupMulti, gradedCupDeg]
    exact hz
  | r + 1, qs, xs, z, hxs, hz => by
    simp only [gradedCupMulti, gradedCupDeg]
    exact C.hAlgCup _ (gradedCupMulti_mem_algY C d₀ r (fun i => qs i.castSucc)
      (fun i => xs i.castSucc) z (fun i => hxs i.castSucc) hz) _ (hxs (Fin.last r))

private lemma algY_cast (C : IsogenyGaloisDescentContext) {d₁ d₂ : ℕ} (h : d₁ = d₂)
    {x : C.H_Y d₁} (hx : x ∈ C.AlgY d₁) :
    (h ▸ x : C.H_Y d₂) ∈ C.AlgY d₂ := by
  subst h
  exact hx

theorem theorem_3_6_isogeny_galois_descent (C : IsogenyGaloisDescentContext) :
    (∀ a : Fin (2 * C.j + 1), Odd (a : ℕ) → C.kunnethTerm a = ⊥) ∧
    C.AlgY_top = ⊤ ∧
    (∀ v : C.V_X, C.galoisAvg v ∈ C.tateSubspace) ∧
    (∀ v ∈ C.AlgY_top.map C.pull, C.galoisAvg v ∈ C.rationalCycleSubspace) ∧
    (∀ v ∈ C.tateSubspace, ∃ w ∈ C.AlgY_top.map C.pull, C.galoisAvg w = v) ∧
    (C.AlgY_top.map C.pull).map C.galoisAvgLinear = C.rationalCycleSubspace ∧
    C.rationalCycleSubspace = C.tateSubspace ∧
    Module.finrank ℚ C.rationalCycleSubspace = Module.finrank ℚ C.tateSubspace := by
  have hcard_ne : (Fintype.card C.G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- 1. Odd-degree SL_2-invariants on Y vanish
  have hOddZero : ∀ a : Fin (2 * C.j + 1), Odd (a : ℕ) → C.kunnethTerm a = ⊥ := by
    intro a hodd
    rw [eq_bot_iff]
    intro v hv
    have hfix := C.hCentralSL2Fix a v hv
    rw [hodd.neg_one_pow, neg_one_smul] at hfix
    have h2v : (2 : ℚ) • v = 0 := by
      have hsub : v - (-v) = 0 := sub_eq_zero.mpr hfix.symm
      rw [sub_neg_eq_add, ← two_smul ℚ v] at hsub
      exact hsub
    have hv0 : v = 0 := (smul_eq_zero.mp h2v).resolve_left (by norm_num)
    simp [hv0]
  -- 2. Derive AlgY_top = ⊤ using our UNCONDITIONALLY PROVED NoncrossingPairing SL_2-invariant spanning!
  have hNonCMAlg : ∀ (q : ℕ) (ι : C.nonCMIdx q),
      (sl2TensorInvSubspace q).map (C.nonCMInvMap q ι) ≤ C.AlgY (2 * q) := by
    intro q ι
    have hSpan := (theorem_3_6_sl2_invariants_unconditional q).2.2
    rw [← hSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨P, rfl⟩, rfl⟩
    obtain ⟨ys, hys, hEq⟩ := C.hAltToLefschetz q ι P
    rw [hEq]
    exact algY_cast C (show 0 + 2 * q = 2 * q by omega)
      (gradedCupFold_mem_algY C 0 q ys C.unitH0 hys C.hUnitAlg)
  have hAlgTop : C.AlgY_top = ⊤ := by
    rw [eq_top_iff, ← C.hKunnethSpan, iSup_le_iff]
    intro a
    rcases Nat.even_or_odd (a : ℕ) with ⟨p, hp⟩ | hodd
    · have hlt : 2 * p < 2 * C.j + 1 := by omega
      have haEq : a = ⟨2 * p, hlt⟩ := Fin.ext (by dsimp; omega)
      rw [haEq]
      refine (C.hEvenKunnethCup p hlt).trans (Submodule.span_le.mpr ?_)
      rintro v ⟨r, qs, hDeg, ι, xs, z, _, hxs, hz, rfl⟩
      exact algY_cast C hDeg
        (gradedCupMulti_mem_algY C (2 * (C.j - p)) r qs xs z
          (fun i => hNonCMAlg (qs i) (ι i) (hxs i))
          (C.hCMAlg (2 * (C.j - p)) hz))
    · rw [hOddZero a hodd]
      exact bot_le
  -- 3. Galois averaging projection onto invariants, image = rationalCycleSubspace = tateSubspace
  have hAvgFixed : ∀ v : C.V_X, C.galoisAvg v ∈ C.tateSubspace := by
    intro v g
    simp only [IsogenyGaloisDescentContext.galoisAvg, map_smul, map_sum]
    congr 1
    simp_rw [← C.hActMul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have hAvgAlg : ∀ v ∈ C.AlgY_top.map C.pull, C.galoisAvg v ∈ C.rationalCycleSubspace := by
    intro v hv
    refine ⟨?_, hAvgFixed v⟩
    simp only [IsogenyGaloisDescentContext.galoisAvg]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => C.hAlgStable g v hv)
  have hPullSurj : ∀ v : C.V_X, v ∈ C.AlgY_top.map C.pull := by
    intro v
    have hpush : C.push v ∈ C.AlgY_top := by
      rw [hAlgTop]
      exact Submodule.mem_top
    have hdegNe : (C.deg : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := C.hDegPos; omega)
    refine ⟨(C.deg : ℚ)⁻¹ • C.push v, Submodule.smul_mem _ _ hpush, ?_⟩
    rw [map_smul, C.hPullPush v, smul_smul, inv_mul_cancel₀ hdegNe, one_smul]
  have hSurj : ∀ v ∈ C.tateSubspace, ∃ w ∈ C.AlgY_top.map C.pull, C.galoisAvg w = v := by
    intro v hv
    refine ⟨v, hPullSurj v, ?_⟩
    have hv' : ∀ g : C.G, C.act g v = v := hv
    simp only [IsogenyGaloisDescentContext.galoisAvg, hv', Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  have hImgEq : (C.AlgY_top.map C.pull).map C.galoisAvgLinear = C.rationalCycleSubspace := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact hAvgAlg v hv
    · rintro v ⟨hvAlg, hvFix⟩
      refine ⟨v, hvAlg, ?_⟩
      have hv' : ∀ g : C.G, C.act g v = v := hvFix
      simp only [IsogenyGaloisDescentContext.galoisAvgLinear, LinearMap.coe_mk, AddHom.coe_mk,
        IsogenyGaloisDescentContext.galoisAvg, hv', Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  have hEq : C.rationalCycleSubspace = C.tateSubspace := by
    apply le_antisymm inf_le_right
    intro v hv
    exact ⟨hPullSurj v, hv⟩
  exact ⟨hOddZero, hAlgTop, hAvgFixed, hAvgAlg, hSurj, hImgEq, hEq, by rw [hEq]⟩

/-! ### Conditional Strong Tate equality given `hMatchDim` and descent inputs (Theorem 3.6) -/

theorem theorem_3_6_strong_tate
    (A : StrongTateAnalyticContext) (C : IsogenyGaloisDescentContext)
    (_hMatchJ : A.j = C.j)
    (hMatchDim : A.comp.parity.evenInvDim = Module.finrank ℚ C.tateSubspace) :
    meromorphicOrderAt A.comp.continuedL 1 = -(Module.finrank ℚ C.tateSubspace : ℤ) ∧
    Module.finrank ℚ C.tateSubspace = Module.finrank ℚ C.rationalCycleSubspace ∧
    C.rationalCycleSubspace = C.tateSubspace := by
  have hDesc := theorem_3_6_isogeny_galois_descent C
  refine ⟨?_, hDesc.2.2.2.2.2.2.2.symm, hDesc.2.2.2.2.2.2.1⟩
  have h1mem : (1 : ℂ) ∈ HalfPlaneGt ((1 : ℝ) / 2) := by
    change (1 : ℝ) / 2 < (1 : ℂ).re
    norm_num
  have hOpenHalf : IsOpen (HalfPlaneGt ((1 : ℝ) / 2)) :=
    isOpen_lt continuous_const Complex.continuous_re
  have hEvenW : Even A.comp.parity.w := by
    rw [A.hWeightEq]
    exact ⟨(A.j : ℤ), by ring⟩
  have hExpDim : expectedInvDim A.comp.parity.w A.comp.parity.evenInvDim =
      A.comp.parity.evenInvDim := by
    simp [expectedInvDim, hEvenW]
  have hIndDiff : DifferentiableOn ℂ A.comp.complementField.induced.logEulerLimit
      (HalfPlaneGt ((1 : ℝ) / 2)) :=
    (theorem_2_2_prime_estimates A.comp.complementField.induced).2.2.2.2
  have hUnitDiff : DifferentiableOn ℂ A.comp.normalizedUnit (HalfPlaneGt ((1 : ℝ) / 2)) :=
    hIndDiff.cexp
  have hUnitAnalytic : AnalyticAt ℂ A.comp.normalizedUnit 1 :=
    hUnitDiff.analyticAt (hOpenHalf.mem_nhds h1mem)
  have hUnitNeZero : A.comp.normalizedUnit 1 ≠ 0 := Complex.exp_ne_zero _
  have hZetaMero : MeromorphicAt A.comp.zeta_incomplete 1 := A.comp.hZeta_mero 1 h1mem
  have hContEq : A.comp.continuedL =
      A.comp.normalizedUnit * (A.comp.zeta_incomplete ^ A.comp.parity.evenInvDim) := by
    funext u
    simp only [PureTensorComparisonContext.continuedL, hExpDim, Pi.mul_apply, Pi.pow_apply]
  rw [hContEq,
    meromorphicOrderAt_mul hUnitAnalytic.meromorphicAt (hZetaMero.pow A.comp.parity.evenInvDim)]
  have hBord : meromorphicOrderAt A.comp.normalizedUnit 1 = (0 : ℤ) :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hUnitAnalytic.meromorphicAt).mp
      ⟨A.comp.normalizedUnit 1, hUnitNeZero, hUnitAnalytic.continuousAt.continuousWithinAt⟩
  have hZpow : meromorphicOrderAt (A.comp.zeta_incomplete ^ A.comp.parity.evenInvDim) 1 =
      ((-(A.comp.parity.evenInvDim : ℤ)) : WithTop ℤ) := by
    rw [meromorphicOrderAt_pow hZetaMero, A.hZetaPole1, ← WithTop.coe_natCast, ← WithTop.coe_mul]
    congr 1
    simp
  rw [hBord, hZpow, hMatchDim]
  exact zero_add _

end RMSatoTate.Proofs
