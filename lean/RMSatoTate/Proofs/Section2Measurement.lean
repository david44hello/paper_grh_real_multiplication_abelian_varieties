-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import RMSatoTate.Defs.Core

/-!
# Proofs for Section 2.1 (Proposition 2.1)

Proves the algebraic, quaternionic, and group-theoretic assertions of Proposition 2.1:
- Slot-indexed block-permutation crossing at a fixed local evaluation label `a` and `m`-step
  iteration (`proposition_2_1_block_crossing`).
- Unit quaternion `2 × 2` matrix determinant, trace, and unitarity
  (`proposition_2_1_unit_quaternion`).
- Surjectivity `π : H →* G` from Chebotarev conjugacy-class coverage (Jordan's finite-group
  coset-counting argument), exact minimal period `residueDeg`, and well-definedness of the
  return element `h_v ∈ H_D` up to `H_D`-conjugacy (`proposition_2_1_surjectivity_and_return`).
- Persistence of Galois endomorphism commutation under composition and inversion
  (`proposition_2_1_endo_commutation`).
-/

public section

open scoped BigOperators Matrix
open RMSatoTate.Defs

namespace RMSatoTate.Proofs

/-! ### Slot-indexed block-permutation crossing at fixed `a` and iteration -/

private theorem blockPerm_comp_assoc
    {G I Q : Type*} [Group G] [MulAction G I] [Group Q]
    (x y z : BlockPermElem G I Q) :
    BlockPermElem.comp (BlockPermElem.comp x y) z =
      BlockPermElem.comp x (BlockPermElem.comp y z) := by
  cases x with | mk px bx =>
  cases y with | mk py by_ =>
  cases z with | mk pz bz =>
  simp only [BlockPermElem.comp, mul_assoc]
  congr 1
  funext j
  simp only [mul_smul]

private theorem blockPerm_comp_one
    {G I Q : Type*} [Group G] [MulAction G I] [Group Q]
    (x : BlockPermElem G I Q) :
    BlockPermElem.comp x BlockPermElem.one = x := by
  cases x with | mk px bx =>
  simp [BlockPermElem.comp, BlockPermElem.one]

private theorem proposition_2_1_block_crossing_step
    {G I Q : Type*} [Group G] [MulAction G I] [Group Q] {a : G}
    (M : MarkedRestrictionCrossing G I Q a) (t : ℕ) (g' : G) :
    BlockPermElem.comp (M.phaseElem t (a * g')) M.frobElem = M.phaseElem (t + 1) g' := by
  simp only [BlockPermElem.comp, MarkedRestrictionCrossing.phaseElem,
    MarkedRestrictionCrossing.frobElem]
  have hperm : (a * g')⁻¹ * a = g'⁻¹ := by group
  refine congrArg₂ BlockPermElem.mk hperm ?_
  funext j
  have hsmul : (a * g')⁻¹ • (a • j) = g'⁻¹ • j := by
    rw [← mul_smul, hperm]
  rw [hsmul]
  set k : I := g'⁻¹ • j
  have hj : j = g' • k := by
    dsimp [k]
    rw [← mul_smul, mul_inv_cancel, one_smul]
  rw [hj]
  have hnat := M.hNaturality g' k
  have hstep : (M.u (a * g') k)⁻¹ * M.r (g' • k) = M.r1 g' k * (M.u g' k)⁻¹ := by
    apply eq_mul_inv_of_mul_eq
    rw [mul_assoc, hnat, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [mul_assoc, hstep, ← mul_assoc, M.hPhaseTransport t g' k]

theorem proposition_2_1_block_crossing
    {G I Q : Type*} [Group G] [MulAction G I] [Group Q] {a : G}
    (M : MarkedRestrictionCrossing G I Q a) (t : ℕ) (g' : G) :
    BlockPermElem.comp (M.phaseElem t (a * g')) M.frobElem = M.phaseElem (t + 1) g' ∧
    ∀ m : ℕ, (BlockPermElem.comp (M.phaseElem t (a ^ m * g'))
      (Nat.iterate (fun x => BlockPermElem.comp x M.frobElem) m BlockPermElem.one)) =
      M.phaseElem (t + m) g' := by
  refine ⟨proposition_2_1_block_crossing_step M t g', fun m => ?_⟩
  induction m generalizing g' with
  | zero =>
    simp [blockPerm_comp_one]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hpow : a ^ (m + 1) * g' = a ^ m * (a * g') := by
      rw [pow_succ, mul_assoc]
    rw [hpow, ← blockPerm_comp_assoc, ih (a * g')]
    have hstep := proposition_2_1_block_crossing_step M (t + m) g'
    simpa [Nat.add_assoc] using hstep

/-! ### Unit quaternion block determinant, trace, and unitarity -/

theorem proposition_2_1_unit_quaternion (z w : ℂ) (h : IsUnitQuat z w) :
    (unitQuatMat z w).det = 1 ∧
    Matrix.trace (unitQuatMat z w) = (2 * z.re : ℝ) ∧
    unitQuatMat z w * (unitQuatMat z w)ᴴ = 1 := by
  have hz : z * starRingEnd ℂ z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  have hw : w * starRingEnd ℂ w = (Complex.normSq w : ℂ) := Complex.mul_conj w
  have hz' : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by rw [mul_comm]; exact hz
  have hw' : starRingEnd ℂ w * w = (Complex.normSq w : ℂ) := by rw [mul_comm]; exact hw
  have h' : (Complex.normSq z : ℂ) + (Complex.normSq w : ℂ) = 1 := by exact_mod_cast h
  refine ⟨?_, ?_, ?_⟩
  · simp only [unitQuatMat, Matrix.det_fin_two_of, Complex.star_def]
    calc z * starRingEnd ℂ z - w * -starRingEnd ℂ w
        = z * starRingEnd ℂ z + w * starRingEnd ℂ w := by ring
      _ = (Complex.normSq z : ℂ) + (Complex.normSq w : ℂ) := by rw [hz, hw]
      _ = 1 := h'
  · simp only [unitQuatMat, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def]
    rw [Complex.add_conj]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unitQuatMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · rw [hz, hw]; exact h'
    · ring
    · ring
    · rw [hw', hz', add_comm]; exact h'

/-! ### Surjectivity via Jordan's finite-group lemma and minimal-period return element -/

private theorem subgroup_eq_top_of_meets_all_conjugacy_classes
    {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G)
    (hmeet : ∀ g : G, ∃ x : G, x * g * x⁻¹ ∈ K) :
    K = ⊤ := by
  classical
  let sK : Finset G := Finset.univ.filter (· ∈ K)
  let nonIdConj : Finset G :=
    Finset.univ.biUnion (fun q : G ⧸ K =>
      let r : G := Quotient.out q
      (sK.erase 1).image (fun k => r * k * r⁻¹))
  have hsub : (Finset.univ : Finset G) ⊆ insert (1 : G) nonIdConj := by
    intro g _
    obtain ⟨x, hx⟩ := hmeet g
    set q : G ⧸ K := QuotientGroup.mk (x⁻¹)
    set r : G := Quotient.out q
    have hrel : r⁻¹ * x⁻¹ ∈ K := by
      have hq : (QuotientGroup.mk r : G ⧸ K) = QuotientGroup.mk (x⁻¹) := Quotient.out_eq q
      exact QuotientGroup.eq.mp hq
    have hxr : x * r ∈ K := by
      have h2 := K.inv_mem hrel
      simpa [mul_inv_rev] using h2
    set k : G := (x * r)⁻¹ * (x * g * x⁻¹) * (x * r)
    have hk : k ∈ K := K.mul_mem (K.mul_mem (K.inv_mem hxr) hx) hxr
    have hconj : r * k * r⁻¹ = g := by
      dsimp [k]
      group
    by_cases h1 : k = 1
    · rw [← hconj, h1]; simp
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_image.mpr ?_⟩
      refine ⟨k, Finset.mem_erase.mpr ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩, hconj⟩
  have hcard_le : Fintype.card G ≤ 1 + Fintype.card (G ⧸ K) * (Fintype.card K - 1) := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    have h1 : (insert (1 : G) nonIdConj).card ≤ 1 + nonIdConj.card := by
      calc (insert (1 : G) nonIdConj).card ≤ nonIdConj.card + 1 := Finset.card_insert_le _ _
        _ = 1 + nonIdConj.card := Nat.add_comm _ _
    have h2 : nonIdConj.card ≤
        ∑ q : G ⧸ K, ((sK.erase 1).image (fun k => Quotient.out q * k * (Quotient.out q)⁻¹)).card :=
      Finset.card_biUnion_le
    have hsK : sK.card = Fintype.card K := by
      dsimp [sK]
      rw [← Fintype.card_subtype]
    have h3 : ∀ q : G ⧸ K,
        ((sK.erase 1).image (fun k => Quotient.out q * k * (Quotient.out q)⁻¹)).card ≤
          Fintype.card K - 1 := by
      intro q
      calc _ ≤ (sK.erase 1).card := Finset.card_image_le
        _ = sK.card - 1 := Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.one_mem⟩)
        _ = Fintype.card K - 1 := by rw [hsK]
    have h4 : (∑ q : G ⧸ K,
        ((sK.erase 1).image (fun k => Quotient.out q * k * (Quotient.out q)⁻¹)).card)
        ≤ Fintype.card (G ⧸ K) * (Fintype.card K - 1) := by
      calc _ ≤ ∑ _q : G ⧸ K, (Fintype.card K - 1) := Finset.sum_le_sum (fun q _ => h3 q)
        _ = Fintype.card (G ⧸ K) * (Fintype.card K - 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  have hlag : Fintype.card G = Fintype.card (G ⧸ K) * Fintype.card K := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    simpa [Nat.card_eq_fintype_card] using this
  have hKpos : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr ⟨⟨1, K.one_mem⟩⟩
  have hidx_le : Fintype.card (G ⧸ K) ≤ 1 := by
    have hmul : Fintype.card (G ⧸ K) * (Fintype.card K - 1) + Fintype.card (G ⧸ K)
        = Fintype.card (G ⧸ K) * Fintype.card K := by
      rw [← mul_add_one, Nat.sub_add_cancel hKpos]
    omega
  have hidx_eq : K.index = 1 := by
    have hpos : 0 < Fintype.card (G ⧸ K) := Fintype.card_pos_iff.mpr ⟨(1 : G)⟩
    have : Fintype.card (G ⧸ K) = 1 := by omega
    simpa [Subgroup.index_eq_card, Nat.card_eq_fintype_card] using this
  exact Subgroup.index_eq_one.mp hidx_eq

theorem proposition_2_1_surjectivity_and_return (M : MeasurementGroupContext) :
    Function.Surjective M.π ∧
    1 ≤ M.residueDeg ∧
    returnElem M.tx M.h_p M.residueDeg ∈ M.H_D ∧
    (∀ k : ℕ, 1 ≤ k → k < M.residueDeg → returnElem M.tx M.h_p k ∉ M.H_D) ∧
    (∀ h₀ ∈ M.H_D, returnElem (M.tx * h₀) M.h_p M.residueDeg =
      h₀⁻¹ * returnElem M.tx M.h_p M.residueDeg * h₀) ∧
    (∀ k : ℕ, returnElem (M.h_p ^ k * M.tx) M.h_p M.residueDeg =
      returnElem M.tx M.h_p M.residueDeg) := by
  have hiter : ∀ n : ℕ,
      (fun q : M.G ⧸ M.GD => M.π M.h_p • q)^[n] (QuotientGroup.mk M.x) =
        QuotientGroup.mk (M.π M.h_p ^ n * M.x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
      rfl
  have hiff : ∀ n : ℕ,
      Function.IsPeriodicPt (fun q : M.G ⧸ M.GD => M.π M.h_p • q) n (QuotientGroup.mk M.x) ↔
      returnElem M.tx M.h_p n ∈ M.H_D := by
    intro n
    rw [Function.IsPeriodicPt, Function.IsFixedPt, hiter, QuotientGroup.eq]
    have hmul : (M.π M.h_p ^ n * M.x)⁻¹ * M.x = (M.x⁻¹ * M.π M.h_p ^ n * M.x)⁻¹ := by group
    rw [hmul, Subgroup.inv_mem_iff]
    simp only [MeasurementGroupContext.H_D, Subgroup.mem_comap, returnElem,
      map_mul, map_inv, map_pow, M.hLift]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have htop : M.π.range = ⊤ :=
      subgroup_eq_top_of_meets_all_conjugacy_classes M.π.range M.hChebotarev
    exact MonoidHom.range_eq_top.mp htop
  · have hperCard :
        Function.IsPeriodicPt (fun q : M.G ⧸ M.GD => M.π M.h_p • q)
          (Fintype.card M.G) (QuotientGroup.mk M.x) := by
      rw [hiff]
      simp only [MeasurementGroupContext.H_D, Subgroup.mem_comap, returnElem,
        map_mul, map_inv, map_pow, pow_card_eq_one, mul_one, inv_mul_cancel]
      exact M.GD.one_mem
    exact Function.minimalPeriod_pos_of_mem_periodicPts
      ⟨Fintype.card M.G, Fintype.card_pos, hperCard⟩
  · exact (hiff M.residueDeg).mp (Function.isPeriodicPt_minimalPeriod _ _)
  · intro k hk1 hklt hmem
    have hper := (hiff k).mpr hmem
    have hle := hper.minimalPeriod_le (by omega : 0 < k)
    dsimp [MeasurementGroupContext.residueDeg] at hklt
    omega
  · intro h₀ _
    simp only [returnElem]
    group
  · intro k
    simp only [returnElem, mul_inv_rev]
    have hcomm : M.h_p ^ M.residueDeg * M.h_p ^ k = M.h_p ^ k * M.h_p ^ M.residueDeg :=
      (Commute.refl M.h_p).pow_pow M.residueDeg k
    calc M.tx⁻¹ * (M.h_p ^ k)⁻¹ * M.h_p ^ M.residueDeg * (M.h_p ^ k * M.tx)
        = M.tx⁻¹ * ((M.h_p ^ k)⁻¹ * (M.h_p ^ M.residueDeg * M.h_p ^ k)) * M.tx := by group
      _ = M.tx⁻¹ * ((M.h_p ^ k)⁻¹ * (M.h_p ^ k * M.h_p ^ M.residueDeg)) * M.tx := by rw [hcomm]
      _ = M.tx⁻¹ * M.h_p ^ M.residueDeg * M.tx := by group

/-! ### Endomorphism commutation closure -/

theorem proposition_2_1_endo_commutation
    {G C Q : Type*} [Group G] [MulAction G C] [Group Q]
    (b : C → Q) (a₁ a₂ : G) (r₁ r₂ : Q)
    (h₁ : CommutesWithGaloisEndo b a₁ r₁)
    (h₂ : CommutesWithGaloisEndo b a₂ r₂) :
    CommutesWithGaloisEndo b (a₁ * a₂) (r₁ * r₂) ∧
    CommutesWithGaloisEndo b a₁⁻¹ r₁⁻¹ := by
  refine ⟨fun c => ?_, fun c => ?_⟩
  · calc (r₁ * r₂) * b c = r₁ * (r₂ * b c) := by rw [mul_assoc]
      _ = r₁ * (b (a₂ • c) * r₂) := by rw [h₂ c]
      _ = (r₁ * b (a₂ • c)) * r₂ := by rw [← mul_assoc]
      _ = (b (a₁ • (a₂ • c)) * r₁) * r₂ := by rw [h₁ (a₂ • c)]
      _ = b ((a₁ * a₂) • c) * (r₁ * r₂) := by rw [mul_smul, mul_assoc]
  · have h := h₁ (a₁⁻¹ • c)
    rw [smul_inv_smul] at h
    calc r₁⁻¹ * b c = r₁⁻¹ * (b c * r₁) * r₁⁻¹ := by group
      _ = r₁⁻¹ * (r₁ * b (a₁⁻¹ • c)) * r₁⁻¹ := by rw [← h]
      _ = b (a₁⁻¹ • c) * r₁⁻¹ := by group

end RMSatoTate.Proofs
