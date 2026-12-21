-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import RMSatoTate.Defs.Analytic
public import RMSatoTate.Defs.Core
public import RMSatoTate.Defs.Scope

/-!
# Section 3 Comparison Proofs (Lemmas 3.1--3.3, Section 3.2, and Theorem 3.4)

Complete proofs of:
- `lemma_3_1_rm_plane_dichotomy`
- `lemma_3_1_open_subgroup_quadratic_twist`
- `lemma_3_2_sym4_invariant_in_nsu2`
- `lemma_3_2_connected_kernel`
- `lemma_3_3_sign_grouped_lift`
- `clifford_orbit_power_trace_match` (telescoping block-arrow matrix conjugacy, all-powers
  CM survival agreement, fixation persistence, first-return period fixation, orbit-coherent
  first-return traces around every cycle, and Frobenius-reciprocity `invDimH = invDimK`)
- `theorem_3_4_double_cover_parity`
- `theorem_3_4_pure_tensor_comparison` (representation-theoretic complete reducibility +
  constructed meromorphic continuation on `Re u > 1 / 2` from agreement ONLY on `Re u > 1`,
  plus uniqueness via the meromorphic identity theorem)
-/

public section

open scoped BigOperators Matrix
open Filter Set
open RMSatoTate.Defs

namespace RMSatoTate.Proofs

/-! ### Lemma 3.1: Dichotomy and open-subgroup-to-global quadratic twist rigidity -/

theorem lemma_3_1_rm_plane_dichotomy_proof (I : RMPlaneDichotomyInput) :
    Xor I.isStronglyIrredSL2 I.isCMWithCommonSign := by
  have hB := I.hCommDimBounds
  have hCases : I.factor.centralizerDimOverE = 1 ∨ I.factor.centralizerDimOverE = 2 := by
    omega
  rcases hCases with h1 | h2
  · left
    refine ⟨I.hDim1.mp h1, ?_⟩
    intro hCM
    have h2' : I.factor.centralizerDimOverE = 2 := I.hDim2.mpr hCM
    omega
  · right
    refine ⟨I.hDim2.mp h2, ?_⟩
    intro hSL2
    have h1' : I.factor.centralizerDimOverE = 1 := I.hDim1.mpr hSL2
    omega

theorem lemma_3_1_open_subgroup_quadratic_twist_proof
    {Γ : Type*} [Group Γ] (P : OpenSubgroupTwistContext Γ) :
    ∃ δ : Γ → ℂ,
      (∀ g : Γ, P.ρ₂ g = δ g • P.ρ₁ g) ∧
      (∀ g : Γ, δ g ^ 2 = 1) ∧
      (∀ g h : Γ, δ (g * h) = δ g * δ h) := by
  have hExistsScalar : ∀ g : Γ, ∃ c : ℂ, P.ρ₂ g = c • P.ρ₁ g := by
    intro g
    let M : Matrix (Fin 2) (Fin 2) ℂ := P.ρ₂ g * P.ρ₁ g⁻¹
    have hM_det : M.det ≠ 0 := by
      dsimp [M]
      rw [Matrix.det_mul, ← P.hDetEq g]
      exact mul_ne_zero (P.hDetNeZero g) (P.hDetNeZero g⁻¹)
    have hComm : ∀ n : P.N, ∃ s : ℂ, s ≠ 0 ∧ M * P.ρ₁ (n : Γ) = s • (P.ρ₁ (n : Γ) * M) := by
      intro n
      have hConjMem : g⁻¹ * (n : Γ) * g ∈ P.N := by
        simpa [mul_assoc] using P.hNormal.conj_mem (n : Γ) n.2 g⁻¹
      let n' : P.N := ⟨g⁻¹ * (n : Γ) * g, hConjMem⟩
      have hRel : P.cN n' • (M * P.ρ₁ (n : Γ)) = P.cN n • (P.ρ₁ (n : Γ) * M) := by
        have hGroup1 : g * (n' : Γ) = (n : Γ) * g := by
          change g * (g⁻¹ * (n : Γ) * g) = (n : Γ) * g; group
        have hGroup2 : (n' : Γ) * g⁻¹ = g⁻¹ * (n : Γ) := by
          change (g⁻¹ * (n : Γ) * g) * g⁻¹ = g⁻¹ * (n : Γ); group
        have hStep : P.ρ₂ g * P.ρ₂ (n' : Γ) = P.ρ₂ (n : Γ) * P.ρ₂ g := by
          rw [← map_mul, ← map_mul, hGroup1]
        rw [P.hProjOnN n', P.hProjOnN n, Matrix.mul_smul, Matrix.smul_mul] at hStep
        have hMulRight := congrArg (fun X => X * P.ρ₁ g⁻¹) hStep
        rw [Matrix.smul_mul, Matrix.smul_mul] at hMulRight
        have hLHS : P.ρ₂ g * P.ρ₁ (n' : Γ) * P.ρ₁ g⁻¹ = M * P.ρ₁ (n : Γ) := by
          dsimp [M]
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, ← map_mul, hGroup2]
        have hRHS : P.ρ₁ (n : Γ) * P.ρ₂ g * P.ρ₁ g⁻¹ = P.ρ₁ (n : Γ) * M := by
          dsimp [M]; rw [Matrix.mul_assoc]
        rw [hLHS, hRHS] at hMulRight
        exact hMulRight
      refine ⟨P.cN n / P.cN n', div_ne_zero (P.hcN_ne n) (P.hcN_ne n'), ?_⟩
      have hc' : P.cN n' ≠ 0 := P.hcN_ne n'
      calc
        M * P.ρ₁ (n : Γ) = (P.cN n')⁻¹ • (P.cN n' • (M * P.ρ₁ (n : Γ))) := by
          rw [smul_smul, inv_mul_cancel₀ hc', one_smul]
        _ = (P.cN n')⁻¹ • (P.cN n • (P.ρ₁ (n : Γ) * M)) := by rw [hRel]
        _ = (P.cN n / P.cN n') • (P.ρ₁ (n : Γ) * M) := by rw [smul_smul, div_eq_inv_mul]
    rcases P.hTrivCent M hM_det hComm with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hMulG := congrArg (fun X => X * P.ρ₁ g) hc
    dsimp only [M] at hMulG
    rw [Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one,
        Matrix.smul_mul, Matrix.one_mul] at hMulG
    exact hMulG
  choose δ hδ using hExistsScalar
  have hSq : ∀ g : Γ, δ g ^ 2 = 1 := by
    intro g
    have hDet := P.hDetEq g
    rw [hδ g, Matrix.det_smul, Fintype.card_fin] at hDet
    have hne := P.hDetNeZero g
    have hMul : (δ g ^ 2 - 1) * (P.ρ₁ g).det = 0 := by linear_combination -hDet
    rcases mul_eq_zero.mp hMul with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hne
  have hMul : ∀ g h : Γ, δ (g * h) = δ g * δ h := by
    intro g h
    have hEq : δ (g * h) • P.ρ₁ (g * h) = (δ g * δ h) • P.ρ₁ (g * h) := by
      calc
        δ (g * h) • P.ρ₁ (g * h) = P.ρ₂ (g * h) := (hδ (g * h)).symm
        _ = P.ρ₂ g * P.ρ₂ h := map_mul P.ρ₂ g h
        _ = (δ g • P.ρ₁ g) * (δ h • P.ρ₁ h) := by rw [hδ g, hδ h]
        _ = (δ g * δ h) • (P.ρ₁ g * P.ρ₁ h) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = (δ g * δ h) • P.ρ₁ (g * h) := by rw [map_mul]
    have hDiff : (δ (g * h) - δ g * δ h) • P.ρ₁ (g * h) = 0 := by
      rw [sub_smul, hEq, sub_self]
    have hMatNe : P.ρ₁ (g * h) ≠ 0 := by
      intro hZero
      have hDet0 : (P.ρ₁ (g * h)).det = 0 := by rw [hZero, Matrix.det_zero]
      exact P.hDetNeZero (g * h) hDet0
    rcases smul_eq_zero.mp hDiff with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hMatNe
  exact ⟨δ, hδ, hSq, hMul⟩

/-! ### Lemma 3.2: Sym^4 invariant in N_{SU(2)}(S^1) and connected kernel -/

theorem lemma_3_2_sym4_invariant_in_nsu2_proof (ζ : ℂ) :
    sym4X2Y2 ≠ 0 ∧
    sym4DiagAct ζ sym4X2Y2 = sym4X2Y2 ∧
    sym4AntiDiagAct ζ sym4X2Y2 = sym4X2Y2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h2 : sym4X2Y2 2 = 0 := congrFun h 2
    simp [sym4X2Y2] at h2
  · funext k
    fin_cases k <;> simp [sym4DiagAct, sym4X2Y2]
  · funext k
    fin_cases k <;> simp [sym4AntiDiagAct, sym4X2Y2]

theorem lemma_3_2_connected_kernel_proof (K : ConnectedKernelContext) :
    (∀ i : Fin K.r, K.compactImageFullSU2 i) ∧
    K.compactDerivedIsFullProd ∧
    (∀ n : Fin K.c → ℤ, K.annMeasured n ↔ K.resT n = 0) := by
  have hEach : ∀ i : Fin K.r, K.compactImageFullSU2 i := fun i =>
    K.hEachSU2 i fun ζ =>
      ⟨(lemma_3_2_sym4_invariant_in_nsu2_proof ζ).2.1,
       (lemma_3_2_sym4_invariant_in_nsu2_proof ζ).2.2⟩
  have hProd : K.compactDerivedIsFullProd := K.hGoursat hEach K.hPairwiseDistinct
  have hTorus : ∀ n : Fin K.c → ℤ, K.annMeasured n ↔ K.resT n = 0 := by
    intro n
    constructor
    · intro hAnn
      have h2 : (2 : ℕ) • K.resT n = 0 := by
        rw [← map_nsmul]
        exact K.hMeasuredSqToT n hAnn
      exact (nsmul_eq_zero_iff_right (by decide : (2 : ℕ) ≠ 0)).mp h2
    · exact K.hTToMeasured n
  exact ⟨hEach, hProd, hTorus⟩

/-! ### Lemma 3.3: Unconditional sign-grouped character extension -/

private lemma sign_act_add (S : SignGroupedTorusContext) (g : S.GD) (x y : S.X) :
    S.act g (x + y) = S.act g x + S.act g y := by
  rcases S.hSurj x with ⟨nx, rfl⟩
  rcases S.hSurj y with ⟨ny, rfl⟩
  rw [← map_add, S.hActCompat, S.hActCompat, S.hActCompat, ← map_add]
  congr 1; funext i; simp [mul_add]

private lemma sign_act_zero (S : SignGroupedTorusContext) (g : S.GD) :
    S.act g 0 = 0 := by
  have h := S.hActCompat g 0
  have h0 : (fun i : Fin S.c => ((S.ε i g : ℤ)) * (0 : Fin S.c → ℤ) i) = 0 := by
    funext i; simp
  rw [map_zero, h0, map_zero] at h
  exact h

private lemma sign_act_mul (S : SignGroupedTorusContext) (g h : S.GD) (x : S.X) :
    S.act (g * h) x = S.act g (S.act h x) := by
  rcases S.hSurj x with ⟨nx, rfl⟩
  rw [S.hActCompat, S.hActCompat, S.hActCompat]
  congr 1; funext i; simp [map_mul, Units.val_mul, mul_assoc]

private lemma sign_act_sum {ι : Type*} (S : SignGroupedTorusContext) (g : S.GD)
    (s : Finset ι) (f : ι → S.X) :
    S.act g (∑ i ∈ s, f i) = ∑ i ∈ s, S.act g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sign_act_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, sign_act_add, ih, Finset.sum_insert ha]

private lemma sign_char_orthogonality {G : Type*} [Group G] [Fintype G]
    (χ₀ χ : G →* ℤˣ) (hne : χ ≠ χ₀) :
    (∑ h : G, ((χ₀ h : ℤ) * (χ h : ℤ))) = 0 := by
  have hExists : ∃ k : G, (χ₀ k : ℤ) * (χ k : ℤ) = -1 := by
    by_contra hAll
    push Not at hAll
    apply hne
    ext k
    have hk := hAll k
    rcases Int.units_eq_one_or (χ₀ k) with h0 | h0 <;>
    rcases Int.units_eq_one_or (χ k) with h1 | h1 <;>
    simp_all
  rcases hExists with ⟨k, hk⟩
  let s : ℤ := ∑ h : G, ((χ₀ h : ℤ) * (χ h : ℤ))
  have hShift : s = ∑ h : G, ((χ₀ (k * h) : ℤ) * (χ (k * h) : ℤ)) :=
    (Fintype.sum_equiv (Equiv.mulLeft k) _ _ (fun _ => rfl)).symm
  have hNeg : s = -s := by
    calc
      s = ∑ h : G, ((χ₀ (k * h) : ℤ) * (χ (k * h) : ℤ)) := hShift
      _ = ∑ h : G, (((χ₀ k : ℤ) * (χ k : ℤ)) * ((χ₀ h : ℤ) * (χ h : ℤ))) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        simp [map_mul, Units.val_mul]; ring
      _ = ((χ₀ k : ℤ) * (χ k : ℤ)) * s := by rw [← Finset.mul_sum]
      _ = -s := by rw [hk]; ring
  linarith

theorem lemma_3_3_sign_grouped_lift_proof (S : SignGroupedTorusContext) (lam : S.X) :
    ∃ n' : Fin S.c → ℤ, S.q n' = lam ∧
      (∀ i : Fin S.c, n' i ≠ 0 → ∀ g ∈ S.stabilizer lam, S.ε i g = 1) ∧
      (∀ eK eH : Fin S.c → ℂ,
        (∀ i : Fin S.c, (∀ g ∈ S.stabilizer lam, S.ε i g = 1) → eK i = eH i) →
        monomialCharacter n' eK = monomialCharacter n' eH) := by
  classical
  rcases S.hSurj lam with ⟨n, hn⟩
  let slice : (S.GD →* ℤˣ) → (Fin S.c → ℤ) := fun χ i => if S.ε i = χ then n i else 0
  let v : (S.GD →* ℤˣ) → S.X := fun χ => S.q (slice χ)
  let chars : Finset (S.GD →* ℤˣ) := Finset.univ.image S.ε
  have hActV : ∀ (g : S.GD) (χ : S.GD →* ℤˣ), S.act g (v χ) = (χ g : ℤ) • v χ := by
    intro g χ; dsimp [v, slice]; rw [S.hActCompat, ← map_zsmul]; congr 1; funext i
    by_cases hEq : S.ε i = χ <;> simp [hEq]
  have hDecompN : n = ∑ χ ∈ chars, slice χ := by
    funext i; rw [Finset.sum_apply, Finset.sum_eq_single (S.ε i)]
    · simp [slice]
    · intro χ _ hne; simp [slice, Ne.symm hne]
    · intro hNotMem; exfalso; exact hNotMem (Finset.mem_image_of_mem S.ε (Finset.mem_univ i))
  have hDecompLam : lam = ∑ χ ∈ chars, v χ := by rw [← hn, hDecompN, map_sum]
  have hProj : ∀ χ₀ ∈ chars,
      (Fintype.card S.GD : ℤ) • v χ₀ = ∑ h : S.GD, (χ₀ h : ℤ) • S.act h lam := by
    intro χ₀ hχ₀
    have hStep1 :
        ∑ h : S.GD, (χ₀ h : ℤ) • S.act h lam =
        ∑ χ ∈ chars, (∑ h : S.GD, ((χ₀ h : ℤ) * (χ h : ℤ))) • v χ := by
      calc
        ∑ h : S.GD, (χ₀ h : ℤ) • S.act h lam
            = ∑ h : S.GD, (χ₀ h : ℤ) • ∑ χ ∈ chars, (χ h : ℤ) • v χ := by
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [hDecompLam, sign_act_sum]; congr 1
              refine Finset.sum_congr rfl fun χ _ => hActV h χ
        _ = ∑ h : S.GD, ∑ χ ∈ chars, ((χ₀ h : ℤ) * (χ h : ℤ)) • v χ := by
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun χ _ => by rw [mul_smul]
        _ = ∑ χ ∈ chars, ∑ h : S.GD, ((χ₀ h : ℤ) * (χ h : ℤ)) • v χ := Finset.sum_comm
        _ = ∑ χ ∈ chars, (∑ h : S.GD, ((χ₀ h : ℤ) * (χ h : ℤ))) • v χ := by
              refine Finset.sum_congr rfl fun χ _ => (Finset.sum_smul ..).symm
    rw [hStep1, Finset.sum_eq_single χ₀]
    · have hSelf : (∑ h : S.GD, ((χ₀ h : ℤ) * (χ₀ h : ℤ))) = (Fintype.card S.GD : ℤ) := by simp
      rw [hSelf]
    · intro χ _ hne; rw [sign_char_orthogonality χ₀ χ hne, zero_smul]
    · intro hNotMem; exact absurd hχ₀ hNotMem
  let n' : Fin S.c → ℤ := fun i => if v (S.ε i) = 0 then 0 else n i
  have hSign : ∀ i : Fin S.c, n' i ≠ 0 → ∀ g ∈ S.stabilizer lam, S.ε i g = 1 := by
    intro i hni g hg
    have hvi : v (S.ε i) ≠ 0 := by intro hv0; apply hni; simp [n', hv0]
    have hMem : S.ε i ∈ chars := Finset.mem_image_of_mem S.ε (Finset.mem_univ i)
    have hEq :
        (Fintype.card S.GD : ℤ) • v (S.ε i) =
        (S.ε i g : ℤ) • ((Fintype.card S.GD : ℤ) • v (S.ε i)) := by
      rw [hProj (S.ε i) hMem]
      calc
        ∑ h : S.GD, (S.ε i h : ℤ) • S.act h lam
            = ∑ h : S.GD, (S.ε i h : ℤ) • S.act h (S.act g lam) := by
              refine Finset.sum_congr rfl fun h _ => ?_
              have hgEq : S.act g lam = lam := hg; rw [hgEq]
        _ = ∑ h : S.GD, (S.ε i h : ℤ) • S.act (h * g) lam := by
              refine Finset.sum_congr rfl fun h _ => by rw [← sign_act_mul]
        _ = ∑ h' : S.GD, (S.ε i (h' * g⁻¹) : ℤ) • S.act h' lam := by
              refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => by simp
        _ = ∑ h' : S.GD, (S.ε i g : ℤ) • ((S.ε i h' : ℤ) • S.act h' lam) := by
              refine Finset.sum_congr rfl fun h' _ => ?_
              rw [smul_smul, map_mul, Units.val_mul, map_inv]
              have hInvEq : (((S.ε i g)⁻¹ : ℤˣ) : ℤ) = (S.ε i g : ℤ) := by
                rcases Int.units_eq_one_or (S.ε i g) with h1 | h1 <;> simp [h1]
              rw [hInvEq, mul_comm]
        _ = (S.ε i g : ℤ) • ∑ h' : S.GD, (S.ε i h' : ℤ) • S.act h' lam :=
              (Finset.smul_sum ..).symm
    rcases Int.units_eq_one_or (S.ε i g) with h1 | hm1
    · exact h1
    · exfalso
      rw [hm1] at hEq
      have hTwo : ((2 * Fintype.card S.GD : ℕ) : ℤ) • v (S.ε i) = 0 := by
        have hAdd : (Fintype.card S.GD : ℤ) • v (S.ε i) + (Fintype.card S.GD : ℤ) • v (S.ε i) = 0 := by
          have hNeg : (Fintype.card S.GD : ℤ) • v (S.ε i) = -((Fintype.card S.GD : ℤ) • v (S.ε i)) := by
            simpa using hEq
          conv_lhs => rhs; rw [hNeg]
          exact add_neg_cancel _
        rw [← add_smul] at hAdd
        have hCast : ((2 * Fintype.card S.GD : ℕ) : ℤ) =
            (Fintype.card S.GD : ℤ) + (Fintype.card S.GD : ℤ) := by push_cast; ring
        rw [hCast]; exact hAdd
      have hTwoNat : (2 * Fintype.card S.GD : ℕ) • v (S.ε i) = 0 := by
        simpa [natCast_zsmul] using hTwo
      have hPos : 0 < 2 * Fintype.card S.GD := by
        have : 0 < Fintype.card S.GD := Fintype.card_pos_iff.mpr ⟨1⟩; omega
      exact hvi ((nsmul_eq_zero_iff_right (Nat.ne_of_gt hPos)).mp hTwoNat)
  refine ⟨n', ?_, hSign, ?_⟩
  · have hDecompN' : n' = ∑ χ ∈ chars, (if v χ = 0 then 0 else slice χ) := by
      funext i; rw [Finset.sum_apply, Finset.sum_eq_single (S.ε i)]
      · by_cases hv : v (S.ε i) = 0 <;> simp [n', slice, hv]
      · intro χ _ hne; by_cases hv : v χ = 0 <;> simp [slice, hv, Ne.symm hne]
      · intro hNotMem; exfalso; exact hNotMem (Finset.mem_image_of_mem S.ε (Finset.mem_univ i))
    rw [hDecompN', map_sum, hDecompLam]
    refine Finset.sum_congr rfl fun χ _ => ?_
    by_cases hv : v χ = 0 <;> simp [hv, v]
  · intro eK eH hAgree
    unfold monomialCharacter
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hni : n' i = 0
    · simp [hni]
    · rw [hAgree i (hSign i hni)]

/-! ### Section 3.2 Eqs. (3.1)--(3.2): Genuine block-arrow Clifford orbit comparison -/

private lemma group_conj_pow {G : Type*} [Group G] (g a : G) (j : ℕ) :
    (g⁻¹ * a * g) ^ j = g⁻¹ * a ^ j * g := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    group

private lemma smul_iterate_eq_pow {G α : Type*} [Group G] [MulAction G α] (a : G) (y : α) (n : ℕ) :
    (fun q : α => a • q)^[n] y = (a ^ n) • y := by
  induction n generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]

private lemma fixedCoset_iff_smul {Place : Type} (C : CliffordOrbitContext Place)
    (o : Fin C.numOrbits) (v : Place) (j : ℕ) (y : C.signTorus.GD ⧸ C.stab o) :
    C.fixedCoset o v j y ↔ (C.frobLabel v) ^ j • y = y := by
  unfold CliffordOrbitContext.fixedCoset CliffordOrbitContext.cosetReturn
  conv_rhs => rw [← Quotient.out_eq y]
  change (Quotient.out y)⁻¹ * C.frobLabel v ^ j * Quotient.out y ∈ C.stab o ↔
    (QuotientGroup.mk (C.frobLabel v ^ j * Quotient.out y) : C.signTorus.GD ⧸ C.stab o) =
      QuotientGroup.mk (Quotient.out y)
  rw [QuotientGroup.eq]
  conv_rhs => rw [← (C.stab o).inv_mem_iff]
  have hGrp : ((C.frobLabel v ^ j * Quotient.out y)⁻¹ * Quotient.out y)⁻¹ =
      (Quotient.out y)⁻¹ * C.frobLabel v ^ j * Quotient.out y := by group
  rw [hGrp]

private lemma orbitMatrixProd_conj {G : Type*} [Group G] {Δ : Subgroup G} {n : ℕ}
    (stepK stepH P Q : (G ⧸ Δ) → Matrix (Fin n) (Fin n) ℂ) (a : G)
    (hPQ : ∀ z, P z * Q z = 1) (hQP : ∀ z, Q z * P z = 1)
    (hStep : ∀ z, stepH z = P (a • z) * stepK z * Q z) :
    ∀ (j : ℕ) (y : G ⧸ Δ),
      orbitMatrixProd stepH a j y = P (a ^ j • y) * orbitMatrixProd stepK a j y * Q y := by
  intro j
  induction j with
  | zero =>
    intro y
    simp [orbitMatrixProd, hPQ y]
  | succ k ih =>
    intro y
    simp only [orbitMatrixProd]
    rw [hStep (a ^ k • y), ih y]
    have hPowSmul : a • (a ^ k • y) = a ^ (k + 1) • y := by
      rw [← mul_smul, ← pow_succ']
    rw [hPowSmul]
    calc
      P (a ^ (k + 1) • y) * stepK (a ^ k • y) * Q (a ^ k • y) *
          (P (a ^ k • y) * orbitMatrixProd stepK a k y * Q y)
          = P (a ^ (k + 1) • y) * stepK (a ^ k • y) *
              (Q (a ^ k • y) * P (a ^ k • y)) * orbitMatrixProd stepK a k y * Q y := by
            simp only [Matrix.mul_assoc]
      _ = P (a ^ (k + 1) • y) * stepK (a ^ k • y) * 1 * orbitMatrixProd stepK a k y * Q y := by
            rw [hQP (a ^ k • y)]
      _ = P (a ^ (k + 1) • y) * (stepK (a ^ k • y) * orbitMatrixProd stepK a k y) * Q y := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]

private lemma orbitMatrixProd_add {G : Type*} [Group G] {Δ : Subgroup G} {n : ℕ}
    (step : (G ⧸ Δ) → Matrix (Fin n) (Fin n) ℂ) (a : G) (m k : ℕ) (y : G ⧸ Δ) :
    orbitMatrixProd step a (m + k) y =
      orbitMatrixProd step a m (a ^ k • y) * orbitMatrixProd step a k y := by
  induction m with
  | zero => simp [orbitMatrixProd]
  | succ r ih =>
    rw [Nat.succ_add]
    simp only [orbitMatrixProd]
    rw [ih, ← Matrix.mul_assoc, ← mul_smul, ← pow_add]

private lemma orbitScalarProd_add {G : Type*} [Group G] {Δ : Subgroup G}
    (step : (G ⧸ Δ) → ℂ) (a : G) (m k : ℕ) (y : G ⧸ Δ) :
    orbitScalarProd step a (m + k) y =
      orbitScalarProd step a m (a ^ k • y) * orbitScalarProd step a k y := by
  induction m with
  | zero => simp [orbitScalarProd]
  | succ r ih =>
    rw [Nat.succ_add]
    simp only [orbitScalarProd]
    rw [ih, ← mul_assoc, ← mul_smul, ← pow_add]

private lemma orbitScalarProd_mul_period {G : Type*} [Group G] {Δ : Subgroup G}
    (step : (G ⧸ Δ) → ℂ) (a : G) (f : ℕ) (y : G ⧸ Δ) (hPer : a ^ f • y = y) :
    ∀ k : ℕ, orbitScalarProd step a (f * k) y = (orbitScalarProd step a f y) ^ k := by
  intro k
  induction k with
  | zero => simp [orbitScalarProd]
  | succ r ih =>
    have hEq : f * (r + 1) = f * r + f := by ring
    rw [hEq, orbitScalarProd_add, hPer, ih, pow_succ]

private lemma frobenius_reciprocity_finrank {G : Type*} [Group G] (Δ : Subgroup G) {d : ℕ}
    (U : UnitaryMatrixRep Δ d) :
    Module.finrank ℂ U.fixedSubspace = Module.finrank ℂ (U.inducedFixedSubspace Δ) := by
  let e : U.inducedFixedSubspace Δ ≃ₗ[ℂ] U.fixedSubspace :=
    { toFun := fun f =>
        ⟨f.1 1, fun s => by
          have h1 := f.2.1 1 s⁻¹
          simp only [one_mul, inv_inv] at h1
          have h2 := f.2.2 (s⁻¹ : G) 1
          rw [mul_one] at h2
          exact (h1.symm.trans h2)⟩
      invFun := fun v =>
        ⟨fun _ => v.1, ⟨fun _ s => (v.2 s⁻¹).symm, fun _ _ => rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by
        apply Subtype.ext
        funext x
        simpa [mul_one] using (f.2.2 x 1).symm
      right_inv := fun _ => rfl }
  exact e.finrank_eq.symm

theorem clifford_orbit_power_trace_match_proof {Place : Type} (C : CliffordOrbitContext Place) :
    (∀ v : Place, ∀ j : ℕ, 1 ≤ j → C.traceH v j = C.traceK v j) ∧
    (∀ o v y, C.fixedCoset o v 1 y → ∀ j : ℕ, 1 ≤ j → C.fixedCoset o v j y) ∧
    (∀ o v y, C.fixedCoset o v (C.firstReturnPeriod o v y) y) ∧
    (∀ o v y,
      Matrix.trace (orbitMatrixProd (C.stepK o v) (C.frobLabel v) (C.firstReturnPeriod o v y)
        (C.frobLabel v • y)) =
      Matrix.trace (orbitMatrixProd (C.stepK o v) (C.frobLabel v) (C.firstReturnPeriod o v y) y)) ∧
    C.invDimH = C.invDimK := by
  have hFirstPos : ∀ o v y, 0 < C.firstReturnPeriod o v y := by
    intro o v y
    let f : (C.signTorus.GD ⧸ C.stab o) → (C.signTorus.GD ⧸ C.stab o) :=
      fun q => C.frobLabel v • q
    have hPosOrd : 0 < orderOf (C.frobLabel v) := orderOf_pos (C.frobLabel v)
    have hMem : y ∈ Function.periodicPts f := by
      refine ⟨orderOf (C.frobLabel v), hPosOrd, ?_⟩
      change f^[orderOf (C.frobLabel v)] y = y
      rw [smul_iterate_eq_pow, pow_orderOf_eq_one, one_smul]
    exact Function.minimalPeriod_pos_of_mem_periodicPts hMem
  have hFirstSmul : ∀ o v y, (C.frobLabel v) ^ (C.firstReturnPeriod o v y) • y = y := by
    intro o v y
    let f : (C.signTorus.GD ⧸ C.stab o) → (C.signTorus.GD ⧸ C.stab o) :=
      fun q => C.frobLabel v • q
    have hPer : Function.IsPeriodicPt f (C.firstReturnPeriod o v y) y :=
      Function.isPeriodicPt_minimalPeriod f y
    rw [← smul_iterate_eq_pow]
    exact hPer
  have hFirstFix : ∀ o v y, C.fixedCoset o v (C.firstReturnPeriod o v y) y :=
    fun o v y => (fixedCoset_iff_smul C o v (C.firstReturnPeriod o v y) y).mpr (hFirstSmul o v y)
  refine ⟨?_, ?_, hFirstFix, ?_, ?_⟩
  · intro v j _
    unfold CliffordOrbitContext.traceH CliffordOrbitContext.traceK
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hFix : C.fixedCoset o v j y
    · simp only [hFix, ↓reduceDIte]
      have hSmulJ : (C.frobLabel v) ^ j • y = y := (fixedCoset_iff_smul C o v j y).mp hFix
      have hMatConj :
          orbitMatrixProd (C.stepH o v) (C.frobLabel v) j y =
            C.conjMat o v y * orbitMatrixProd (C.stepK o v) (C.frobLabel v) j y * C.conjMatInv o v y := by
        have h := orbitMatrixProd_conj (C.stepK o v) (C.stepH o v) (C.conjMat o v)
          (C.conjMatInv o v) (C.frobLabel v) (C.hConjInv o v) (C.hConjInv' o v)
          (C.hStepConj o v) j y
        rwa [hSmulJ] at h
      have hTraceEq :
          Matrix.trace (orbitMatrixProd (C.stepH o v) (C.frobLabel v) j y) =
            Matrix.trace (orbitMatrixProd (C.stepK o v) (C.frobLabel v) j y) := by
        calc
          Matrix.trace (orbitMatrixProd (C.stepH o v) (C.frobLabel v) j y)
              = Matrix.trace (C.conjMat o v y *
                  (orbitMatrixProd (C.stepK o v) (C.frobLabel v) j y * C.conjMatInv o v y)) := by
                rw [hMatConj, Matrix.mul_assoc]
          _ = Matrix.trace ((orbitMatrixProd (C.stepK o v) (C.frobLabel v) j y *
                  C.conjMatInv o v y) * C.conjMat o v y) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (orbitMatrixProd (C.stepK o v) (C.frobLabel v) j y *
                  (C.conjMatInv o v y * C.conjMat o v y)) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace (orbitMatrixProd (C.stepK o v) (C.frobLabel v) j y) := by
                rw [C.hConjInv' o v y, Matrix.mul_one]
      have hDvd : C.firstReturnPeriod o v y ∣ j := by
        have hPerJ : Function.IsPeriodicPt (fun q : C.signTorus.GD ⧸ C.stab o => C.frobLabel v • q) j y := by
          change (fun q => C.frobLabel v • q)^[j] y = y
          rw [smul_iterate_eq_pow]; exact hSmulJ
        exact Function.IsPeriodicPt.minimalPeriod_dvd hPerJ
      rcases hDvd with ⟨k, hk⟩
      have hMonEq :
          monomialCharacter (C.nLift o)
            (fun i => orbitScalarProd (fun z => C.stepEH o v z i) (C.frobLabel v) j y) =
          monomialCharacter (C.nLift o)
            (fun i => orbitScalarProd (fun z => C.stepEK o v z i) (C.frobLabel v) j y) := by
        unfold monomialCharacter
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only
        by_cases h0 : C.nLift o i = 0
        · simp [h0]
        · rw [hk,
              orbitScalarProd_mul_period _ _ _ y (hFirstSmul o v y) k,
              orbitScalarProd_mul_period _ _ _ y (hFirstSmul o v y) k]
          congr 2
          exact C.hFirstReturnCMAgree o v y i (C.hNLiftSurv o i h0)
      rw [hTraceEq, hMonEq]
    · simp only [hFix, ↓reduceDIte]
  · intro o v y h1 j _
    unfold CliffordOrbitContext.fixedCoset CliffordOrbitContext.cosetReturn at h1 ⊢
    rw [pow_one] at h1
    rw [← group_conj_pow]
    exact (C.stab o).pow_mem h1 j
  · intro o v y
    set f := C.firstReturnPeriod o v y
    have hfPos : 1 ≤ f := hFirstPos o v y
    have hfEq : f = (f - 1) + 1 := (Nat.sub_add_cancel hfPos).symm
    have hLHS :
        orbitMatrixProd (C.stepK o v) (C.frobLabel v) f (C.frobLabel v • y) =
          C.stepK o v y * orbitMatrixProd (C.stepK o v) (C.frobLabel v) (f - 1) (C.frobLabel v • y) := by
      conv_lhs => rw [hfEq]
      simp only [orbitMatrixProd]
      have hSmul : (C.frobLabel v) ^ (f - 1) • (C.frobLabel v • y) = y := by
        rw [← mul_smul, ← pow_succ, ← hfEq]
        exact hFirstSmul o v y
      rw [hSmul]
    have hRHS :
        orbitMatrixProd (C.stepK o v) (C.frobLabel v) f y =
          orbitMatrixProd (C.stepK o v) (C.frobLabel v) (f - 1) (C.frobLabel v • y) * C.stepK o v y := by
      conv_lhs => rw [hfEq]
      rw [orbitMatrixProd_add]
      simp [orbitMatrixProd]
    rw [hLHS, hRHS]
    exact Matrix.trace_mul_comm _ _
  · unfold CliffordOrbitContext.invDimH CliffordOrbitContext.invDimK
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases hT : C.isTrivialBType o
    · simp only [hT, ↓reduceIte]
      exact frobenius_reciprocity_finrank (C.stab o) (C.rho o)
    · simp [hT]

/-! ### Theorem 3.4: Double-cover parity, complete reducibility, and constructed continuation -/

theorem theorem_3_4_double_cover_parity_proof (D : DoubleCoverWeightContext) :
    (Odd D.w → ∀ v : D.V, D.centralAct v = v → v = 0) ∧
    (Odd D.w → expectedInvDim D.w D.evenInvDim = 0) ∧
    (Even D.w → expectedInvDim D.w D.evenInvDim = D.evenInvDim) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hOdd v hv
    have hNegOne : (-1 : ℂ) ^ D.w = -1 := Odd.neg_one_zpow hOdd
    dsimp [DoubleCoverWeightContext.centralAct] at hv
    rw [hNegOne, neg_one_smul] at hv
    have hTwo : (2 : ℂ) • v = 0 := by
      have hSum : v + v = 0 := by
        conv_lhs => lhs; rw [← hv]
        exact neg_add_cancel v
      calc
        (2 : ℂ) • v = ((1 : ℂ) + 1) • v := by norm_num
        _ = v + v := by rw [add_smul, one_smul]
        _ = 0 := hSum
    rcases smul_eq_zero.mp hTwo with h20 | hv0
    · norm_num at h20
    · exact hv0
  · intro hOdd
    have hNotEven : ¬ Even D.w := Int.not_even_iff_odd.mpr hOdd
    simp [expectedInvDim, hNotEven]
  · intro hEven
    simp [expectedInvDim, hEven]

private lemma submodular_split_helper
    {α : Type*} [DistribLattice α] [OrderBot α]
    (S : SubmodularCost α) (P : α) (n : ℕ) (J : Fin n → α)
    (hDisj : Pairwise (fun i j => J i ⊓ J j = ⊥)) :
    (∑ k : Fin n, S.cost (P ⊓ J k)) ≤ S.cost P + ∑ k : Fin n, S.cost (J k) := by
  have hTele : ∀ (s : Finset (Fin n)) (Q : α),
      (∑ k ∈ s, S.cost (Q ⊓ J k)) + S.cost (Q ⊔ s.sup J) ≤ S.cost Q + ∑ k ∈ s, S.cost (J k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro Q; simp
    | insert a t ha iht =>
      intro Q
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sup_insert]
      have hStepQ := S.hSubmod Q (J a)
      have hRec := iht (Q ⊔ J a)
      have hEqSum : ∑ k ∈ t, S.cost ((Q ⊔ J a) ⊓ J k) = ∑ k ∈ t, S.cost (Q ⊓ J k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : a ≠ k := fun h => ha (h ▸ hk)
        rw [inf_sup_right, hDisj hne, sup_bot_eq]
      rw [hEqSum, sup_assoc] at hRec
      linarith
  have hAll := hTele Finset.univ P
  have hNn := S.hNonneg (P ⊔ Finset.univ.sup J)
  linarith

private lemma canonicalPrimePowSum_eq_add (isRetained : ℕ → Prop) [DecidablePred isRetained]
    (b : ℕ → ℕ → ℂ) (x : ℝ) (hx : 1 ≤ x) :
    canonicalPrimePowSum isRetained b x =
      canonicalPrimeLogSum isRetained b x + canonicalHigherPowSum isRetained b x := by
  unfold canonicalPrimePowSum canonicalPrimeLogSum canonicalHigherPowSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hPLe : p ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have hPLeR : (p : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hPLe
  set M : ℕ := ⌊Real.log x / Real.log 2⌋₊ + 1
  have hSplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hSplit, Finset.sum_insert (by simp)]
  simp [hPLeR]

lemma isPreconnected_halfPlaneGt (σ : ℝ) : IsPreconnected (HalfPlaneGt σ) := by
  have hConv : Convex ℝ (HalfPlaneGt σ) := by
    intro x hx y hy a b ha hb hab
    have hx' : σ < x.re := hx
    have hy' : σ < y.re := hy
    show σ < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    by_cases ha0 : a = 0
    · subst ha0; simp at hab; subst hab; linarith
    · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * σ < a * x.re := mul_lt_mul_of_pos_left hx' haPos
      have h2 : b * σ ≤ b * y.re := mul_le_mul_of_nonneg_left hy'.le hb
      have h3 : a * σ + b * σ = σ := by rw [← add_mul, hab, one_mul]
      linarith
  exact hConv.isPreconnected

lemma primeEstimate_fejer_bound (E : PrimeEstimateContext) :
    ∃ C_U : ℝ, 0 ≤ C_U ∧ ∀ α : ℝ, ∀ X : ℝ, 1 ≤ X →
      (canonicalFejerRamp E.isRetainedPrime E.b α X).re ≤ C_U * X * Real.log (2 + |α|) := by
  refine ⟨(E.C_cost + E.C_scalar / Real.log 2) / E.eps ^ 2, ?_, ?_⟩
  · have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_nonneg (add_nonneg E.hCostNonneg (div_nonneg E.hScalarNonneg hLog2Pos.le))
      (sq_nonneg E.eps)
  · intro α X hX
    have hArea := E.hAreaIneq α X hX
    have hSubmod := submodular_split_helper E.submod (E.profileP α X) (E.numSlots α X)
      (E.slotJ α X) (E.hSlotDisj α X)
    have hCost := E.hProfilePlusSlotsCost α X hX
    have hQuad := E.hQuadExpand α X hX
    have hLin := E.hLinZero E.hNoInv α X hX
    have hRect := E.hScalarRect α X hX
    rw [hLin] at hQuad
    have hEpsRamp :
        E.eps ^ 2 * (canonicalFejerRamp E.isRetainedPrime E.b α X).re ≤
          E.C_cost * X * Real.log (2 + |α|) + E.C_scalar * X := by
      change E.eps ^ 2 * (canonicalFejerRamp E.isRetainedPrime
        (fun p j => ∑ h ∈ E.supp p, (E.prob p h : ℂ) * Matrix.trace (E.U.ρ (h ^ j))) α X).re ≤ _
      linarith
    have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLogLe : Real.log 2 ≤ Real.log (2 + |α|) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg α])
    have hEps2Pos : 0 < E.eps ^ 2 := sq_pos_of_pos E.hEpsPos
    have hScal : E.C_scalar * X ≤ (E.C_scalar / Real.log 2) * X * Real.log (2 + |α|) := by
      have h1 : E.C_scalar * X = (E.C_scalar / Real.log 2) * X * Real.log 2 := by
        field_simp [ne_of_gt hLog2Pos]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hLogLe
        (mul_nonneg (div_nonneg E.hScalarNonneg hLog2Pos.le) (by linarith))
    have hBound : E.eps ^ 2 * (canonicalFejerRamp E.isRetainedPrime E.b α X).re ≤
        (E.C_cost + E.C_scalar / Real.log 2) * X * Real.log (2 + |α|) := by
      calc
        E.eps ^ 2 * (canonicalFejerRamp E.isRetainedPrime E.b α X).re
            ≤ E.C_cost * X * Real.log (2 + |α|) + E.C_scalar * X := hEpsRamp
        _ ≤ E.C_cost * X * Real.log (2 + |α|) +
              (E.C_scalar / Real.log 2) * X * Real.log (2 + |α|) := by linarith
        _ = (E.C_cost + E.C_scalar / Real.log 2) * X * Real.log (2 + |α|) := by ring
    calc
      (canonicalFejerRamp E.isRetainedPrime E.b α X).re
          = (E.eps ^ 2 * (canonicalFejerRamp E.isRetainedPrime E.b α X).re) / E.eps ^ 2 := by
            rw [mul_div_cancel_left₀ _ (ne_of_gt hEps2Pos)]
      _ ≤ ((E.C_cost + E.C_scalar / Real.log 2) * X * Real.log (2 + |α|)) / E.eps ^ 2 :=
            div_le_div_of_nonneg_right hBound hEps2Pos.le
      _ = (E.C_cost + E.C_scalar / Real.log 2) / E.eps ^ 2 * X * Real.log (2 + |α|) := by ring

lemma primeEstimate_logEulerLimit_diff (E : PrimeEstimateContext) :
    DifferentiableOn ℂ E.logEulerLimit (HalfPlaneGt ((1 : ℝ) / 2)) := by
  have hPowO : canonicalPrimePowSum E.isRetainedPrime E.b
      =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) :=
    E.hFourierExtract (primeEstimate_fejer_bound E)
  have hHigherO :
      canonicalHigherPowSum E.isRetainedPrime E.b =O[atTop]
      (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) := by
    refine E.hChebyshevHigher.trans ?_
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
    have hSqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hLogGe1 : (1 : ℝ) ≤ Real.log (2 * x) := by
      have hExp1 : Real.exp 1 ≤ 2 * x := by have := Real.exp_pos 1; linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (2 * x) := Real.log_le_log (Real.exp_pos 1) hExp1
    have hSq : (1 : ℝ) ≤ (Real.log (2 * x)) ^ 2 := by nlinarith
    rw [one_mul, Real.norm_of_nonneg hSqrt,
        Real.norm_of_nonneg (mul_nonneg hSqrt (sq_nonneg _))]
    nlinarith
  have hLogSumO :
      canonicalPrimeLogSum E.isRetainedPrime E.b =O[atTop]
      (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) := by
    have hDiffO := hPowO.sub hHigherO
    refine hDiffO.congr' ?_ EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [canonicalPrimePowSum_eq_add E.isRetainedPrime E.b x hx]
    ring
  exact (E.hPartialSummation hLogSumO).2.2

theorem theorem_3_4_pure_tensor_comparison_proof (C : PureTensorComparisonContext) :
    IsCompletelyReducible C.actM ∧
    (∀ v : C.complementField.Place, ∀ j : ℕ, 1 ≤ j →
      C.clifford.traceH v j = C.clifford.traceK v j) ∧
    C.clifford.invDimH = expectedInvDim C.parity.w C.parity.evenInvDim ∧
    HolomorphicUnitOn C.normalizedUnit (HalfPlaneGt ((1 : ℝ) / 2)) ∧
    MeromorphicOn C.continuedL (HalfPlaneGt ((1 : ℝ) / 2)) ∧
    (∀ u ∈ HalfPlaneGt 1, C.continuedL u = C.L_incomplete (u + (C.parity.w : ℂ) / 2)) ∧
    (∀ L_ext : ℂ → ℂ, MeromorphicOn L_ext (HalfPlaneGt ((1 : ℝ) / 2)) →
      (∀ u ∈ HalfPlaneGt 1, L_ext u = C.L_incomplete (u + (C.parity.w : ℂ) / 2)) →
      ∀ u ∈ HalfPlaneGt ((1 : ℝ) / 2), L_ext =ᶠ[nhdsWithin u {u}ᶜ] C.continuedL) := by
  have hSemi : IsCompletelyReducible C.actM := by
    intro U hUInv
    let W : Submodule ℂ C.Ind_space := U.map C.emb
    have hWInv : ∀ g : C.G_alg, W.map (C.actInd g) ≤ W := by
      intro g y hy
      rcases hy with ⟨z, ⟨x, hxU, rfl⟩, rfl⟩
      refine ⟨C.actM g x, hUInv g ⟨x, hxU, rfl⟩, ?_⟩
      exact C.hEmbEquiv g x
    rcases C.hIndReductive W hWInv with ⟨W', hW'Inv, hCompl⟩
    let U' : Submodule ℂ C.M_space := W'.comap C.emb
    refine ⟨U', ?_, ?_⟩
    · intro g x hx
      rcases hx with ⟨u, huU', rfl⟩
      change C.emb (C.actM g u) ∈ W'
      rw [C.hEmbEquiv g u]
      exact hW'Inv g ⟨C.emb u, huU', rfl⟩
    · rw [isCompl_iff]
      constructor
      · rw [disjoint_iff, eq_bot_iff]
        intro x ⟨hxU, hxU'⟩
        have hMemBot : C.emb x ∈ W ⊓ W' := ⟨⟨x, hxU, rfl⟩, hxU'⟩
        rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hMemBot
        exact C.hEmbInj (by rwa [map_zero])
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        have hMemTop : C.emb x ∈ W ⊔ W' := by rw [hCompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hMemTop with ⟨w, ⟨u, huU, rfl⟩, w', hw', hSum⟩
        have hSubMem : x - u ∈ U' := by
          change C.emb (x - u) ∈ W'
          rw [map_sub]
          have hEq : C.emb x - C.emb u = w' := by
            rw [← hSum]; abel
          rwa [hEq]
        have hDecomp : x = u + (x - u) := by abel
        rw [hDecomp]
        exact Submodule.add_mem_sup huU hSubMem
  have hCliff := clifford_orbit_power_trace_match_proof C.clifford
  have hInv : C.clifford.invDimH = expectedInvDim C.parity.w C.parity.evenInvDim :=
    hCliff.2.2.2.2.trans C.hInvDimMatch
  have hDiffLim : DifferentiableOn ℂ C.complementField.induced.logEulerLimit
      (HalfPlaneGt ((1 : ℝ) / 2)) :=
    primeEstimate_logEulerLimit_diff C.complementField.induced
  have hUnit : HolomorphicUnitOn C.normalizedUnit (HalfPlaneGt ((1 : ℝ) / 2)) :=
    ⟨hDiffLim.cexp, fun u _ => Complex.exp_ne_zero _⟩
  set e := expectedInvDim C.parity.w C.parity.evenInvDim
  have hOpenHalf : IsOpen (HalfPlaneGt ((1 : ℝ) / 2)) :=
    isOpen_lt continuous_const Complex.continuous_re
  have hUnitMero : MeromorphicOn C.normalizedUnit (HalfPlaneGt ((1 : ℝ) / 2)) :=
    fun u hu => (hUnit.1.analyticAt (hOpenHalf.mem_nhds hu)).meromorphicAt
  have hContMero : MeromorphicOn C.continuedL (HalfPlaneGt ((1 : ℝ) / 2)) :=
    hUnitMero.mul (C.hZeta_mero.pow e)
  have hAgree1 : ∀ u ∈ HalfPlaneGt 1,
      C.continuedL u = C.L_incomplete (u + (C.parity.w : ℂ) / 2) :=
    fun u hu => (C.hEulerAbsoluteConv u hu).symm
  have hUnique : ∀ L_ext : ℂ → ℂ, MeromorphicOn L_ext (HalfPlaneGt ((1 : ℝ) / 2)) →
      (∀ u ∈ HalfPlaneGt 1, L_ext u = C.L_incomplete (u + (C.parity.w : ℂ) / 2)) →
      ∀ u ∈ HalfPlaneGt ((1 : ℝ) / 2), L_ext =ᶠ[nhdsWithin u {u}ᶜ] C.continuedL := by
    intro L_ext hExtMero hExtAgree u hu
    let Dfun : ℂ → ℂ := fun z => L_ext z - C.continuedL z
    have hDMero : MeromorphicOn Dfun (HalfPlaneGt ((1 : ℝ) / 2)) := hExtMero.sub hContMero
    have hDAt2 : meromorphicOrderAt Dfun (2 : ℂ) = ⊤ := by
      rw [meromorphicOrderAt_eq_top_iff]
      have hOpen1 : IsOpen (HalfPlaneGt 1) := isOpen_lt continuous_const Complex.continuous_re
      have hMem2 : (2 : ℂ) ∈ HalfPlaneGt 1 := by show (1 : ℝ) < (2 : ℂ).re; norm_num
      refine Filter.eventually_of_mem (nhdsWithin_le_nhds (hOpen1.mem_nhds hMem2)) fun z hz => ?_
      dsimp [Dfun]
      rw [hExtAgree z hz, hAgree1 z hz, sub_self]
    have h2Mem : (2 : ℂ) ∈ HalfPlaneGt ((1 : ℝ) / 2) := by
      show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num
    have hTopU : meromorphicOrderAt Dfun u = ⊤ :=
      hDMero.meromorphicOrderAt_eq_top_of_isPreconnected (isPreconnected_halfPlaneGt _) h2Mem hu hDAt2
    have hZeroU : Dfun =ᶠ[nhdsWithin u {u}ᶜ] 0 := meromorphicOrderAt_eq_top_iff.mp hTopU
    filter_upwards [hZeroU] with z hz
    exact sub_eq_zero.mp hz
  exact ⟨hSemi, hCliff.1, hInv, hUnit, hContMero, hAgree1, hUnique⟩

end RMSatoTate.Proofs
