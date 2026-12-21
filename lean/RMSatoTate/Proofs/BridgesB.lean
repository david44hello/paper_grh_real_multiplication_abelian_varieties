-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import RMSatoTate.Defs.Analytic
public import RMSatoTate.Defs.Applications
public import RMSatoTate.Defs.BridgesB
public import RMSatoTate.Defs.Core
public import RMSatoTate.Proofs.Section2Primes

/-!
# Proofs for Paper-Specific Deduction Bridges (Section 2 & Theorem 3.4 Descent)

Proves all three Section 2 and Theorem 3.4 deduction bridges:
- **Bridge B1 (`proposition_2_1_ordered_line_transport_bridge`,
  `proposition_2_1_special_fibre_centralizer_eq`,
  `proposition_2_1_marked_clifford_transport_bridge`):**
  Block structure from `CommutesWithGaloisEndo` (diagonal for `ε = +1`; anti-diagonal for `ε = -1`
  mapping each coordinate line into the opposite one, possibly to zero, with scalar square;
  separate unit-quaternion clause `R ^ 2 = -1`), separate invertible coset-lift conjugation
  transport of ordered eigenvalues `(μ₀, μ₁)` by `ε(x)` (with `‖z‖ = 1` for `z^(ε(x))`), special-fibre centralizer dimension
  saturation `M_sub = ⊤` via `ℂ ⊗[ℚ] C_ret`, and direct construction of `CliffordOrbitContext`
  (`hStepConj` from `T.hFirstReturnConj` via `coherent_cycle_conjugator_of_first_return_conj`,
  and `hFirstReturnCMAgree` from centralizer saturation + coset-lift conjugation transport).
- **Bridge B2 (`theorem_2_2_independent_band_expansion_bridge`,
  `corollary_2_3_induced_unitary_rep`, `corollary_2_3_hInducedOrbit_bridge`):**
  - Proves distinct-band lag separation from `bandLen < Real.log 2`, Haar vanishing of
    `entrySignal` from `U.fixedSubspace = ⊥` and left Haar invariance, `2 d²` unitary frame
    invariance, and proves the displayed summed expected-correlation expansion for `1 ≤ X` with
    literal zero linear contribution from the supplied `1 ≤ X` distinct-band expectation
    factorization, per-band mean, Fubini interchange, and integrability.
  - Constructs the finite-index induced unitary representation `Ind_{H_D}^H W`, derives
    `(Ind W).fixedSubspace = ⊥` from `W.fixedSubspace = ⊥` by Frobenius reciprocity
    (the bridge supplies `D.hWNoInv`), proves `tr((Ind W)(h^m)) = inducedFrobTrace H_D W h m`,
    and proves the numerical orbit identity from the supplied finite support `supp` and real
    weights `prob` (probability-law conditions are external).
- **Bridge B3 (`theorem_3_4_finite_extension_descent_bridge`):**
  Proves subquotient complete reducibility, finite-index normal induction complete
  reducibility (`IsCompletelyReducible (frobIndAct K_D B actB)` via coset-twisted direct
  sums and Maschke averaging over `K_D ⧸ B`), constructs the canonical injective
  `Γ_D`-equivariant Frobenius embedding `emb : M_space →ₗ[ℂ] Ind_space`, and from the separate
  theorem argument `hZariskiDense` (matrix-coefficient density implication, outside
  `FiniteExtensionDescentContext`) constructs an abstract `K_D`-action `actKD` extending
  `actΓD` (algebraic-group interpretation of `K_D` is external) and proves
  `IsCompletelyReducible actKD`, `IsCompletelyReducible actΓD`, and equality of fixed
  subspaces.
-/

public section

open scoped BigOperators Matrix TensorProduct
open MeasureTheory
open RMSatoTate.Defs

namespace RMSatoTate.Proofs

/-! ============================================================================
    BRIDGE B1: Proposition 2.1 Ordered-Line Return & Simultaneous Transport
    ============================================================================ -/

private lemma int_units_eq_one_or_neg_one (u : ℤˣ) : u = 1 ∨ u = -1 :=
  Int.units_eq_one_or u

/-- Block structure and interchanging-return square theorem from `CommutesWithGaloisEndo` on
`F : DiagonalizedCMField G C` (a `G`-set `C` with two separated functions permuted by `ε`;
quadratic CM-field and embedding interpretations are external):
1. `F.ε a = 1` forces `R` to be diagonal (`R 0 1 = 0 ∧ R 1 0 = 0`).
2. `F.ε a = -1` forces `R` to be anti-diagonal (`R 0 0 = 0 ∧ R 1 1 = 0`), mapping each coordinate
   line `![1, 0]` and `![0, 1]` into the opposite one (possibly to zero; invertibility is not
   required), with scalar square `R ^ 2 = diag2 (R 0 1 * R 1 0) (R 0 1 * R 1 0)`.
3. Separate unit-quaternion clause (`IsUnitQuat z w`, `CommutesWithGaloisEndo F.emb a (unitQuatMat z w)`,
   and `F.ε a = -1` imply `z = 0` and `(unitQuatMat z w) ^ 2 = -1`), and separate invertible
   conjugation clauses (`Xinv * X = 1`, `X * Xinv = 1`, `CommutesWithGaloisEndo F.emb x X`, plus
   `‖z‖ = 1` for `z^(F.ε x)`). -/
theorem proposition_2_1_ordered_line_transport_bridge
    {G C : Type*} [Group G] [MulAction G C]
    (F : DiagonalizedCMField G C) :
    (∀ (a : G) (R : Matrix (Fin 2) (Fin 2) ℂ),
      CommutesWithGaloisEndo F.emb a R → F.ε a = 1 →
        R 0 1 = 0 ∧ R 1 0 = 0 ∧ R = diag2 (R 0 0) (R 1 1)) ∧
    (∀ (a : G) (R : Matrix (Fin 2) (Fin 2) ℂ),
      CommutesWithGaloisEndo F.emb a R → F.ε a = -1 →
        R 0 0 = 0 ∧ R 1 1 = 0 ∧ R = antiDiag2 (R 0 1) (R 1 0) ∧
        R *ᵥ ![1, 0] = R 1 0 • ![0, 1] ∧
        R *ᵥ ![0, 1] = R 0 1 • ![1, 0] ∧
        R ^ 2 = diag2 (R 0 1 * R 1 0) (R 0 1 * R 1 0) ∧
        CommutesWithGaloisEndo F.emb (a ^ 2) (R ^ 2)) ∧
    (∀ (a : G) (z w : ℂ), IsUnitQuat z w →
      CommutesWithGaloisEndo F.emb a (unitQuatMat z w) → F.ε a = -1 →
        z = 0 ∧ (unitQuatMat z w) ^ 2 = -(1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ (x : G) (X Xinv : Matrix (Fin 2) (Fin 2) ℂ) (μ₀ μ₁ : ℂ),
      Xinv * X = 1 → X * Xinv = 1 →
      CommutesWithGaloisEndo F.emb x X →
      Xinv * diag2 μ₀ μ₁ * X =
        if F.ε x = 1 then diag2 μ₀ μ₁ else diag2 μ₁ μ₀) ∧
    (∀ (x : G) (X Xinv : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ),
      Xinv * X = 1 → X * Xinv = 1 → ‖z‖ = 1 →
      CommutesWithGaloisEndo F.emb x X →
      (Xinv * diag2 z (star z) * X) 0 0 = z ^ (F.ε x : ℤ)) := by
  have hDiff : F.emb₁ F.c₀ - F.emb₂ F.c₀ ≠ 0 := sub_ne_zero.mpr F.hSep
  have hDiff' : F.emb₂ F.c₀ - F.emb₁ F.c₀ ≠ 0 := sub_ne_zero.mpr F.hSep.symm
  have hDiag : ∀ (a : G) (R : Matrix (Fin 2) (Fin 2) ℂ),
      CommutesWithGaloisEndo F.emb a R → F.ε a = 1 →
        R 0 1 = 0 ∧ R 1 0 = 0 ∧ R = diag2 (R 0 0) (R 1 1) := by
    intro a R hComm hEps
    have h0 := hComm F.c₀
    have h01 := congrFun (congrFun h0 0) 1
    have h10 := congrFun (congrFun h0 1) 0
    simp only [DiagonalizedCMField.emb, diag2, F.hAct₁, F.hAct₂, hEps, ↓reduceIte,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add] at h01 h10
    have hr01 : R 0 1 = 0 := by
      have hmul : R 0 1 * (F.emb₂ F.c₀ - F.emb₁ F.c₀) = 0 := by linear_combination h01
      exact (mul_eq_zero.mp hmul).resolve_right hDiff'
    have hr10 : R 1 0 = 0 := by
      have hmul : R 1 0 * (F.emb₁ F.c₀ - F.emb₂ F.c₀) = 0 := by linear_combination h10
      exact (mul_eq_zero.mp hmul).resolve_right hDiff
    refine ⟨hr01, hr10, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag2, hr01, hr10]
  have hAnti : ∀ (a : G) (R : Matrix (Fin 2) (Fin 2) ℂ),
      CommutesWithGaloisEndo F.emb a R → F.ε a = -1 →
        R 0 0 = 0 ∧ R 1 1 = 0 ∧ R = antiDiag2 (R 0 1) (R 1 0) ∧
        R *ᵥ ![1, 0] = R 1 0 • ![0, 1] ∧
        R *ᵥ ![0, 1] = R 0 1 • ![1, 0] ∧
        R ^ 2 = diag2 (R 0 1 * R 1 0) (R 0 1 * R 1 0) ∧
        CommutesWithGaloisEndo F.emb (a ^ 2) (R ^ 2) := by
    intro a R hComm hEps
    have hNe : F.ε a ≠ 1 := by rw [hEps]; decide
    have h0 := hComm F.c₀
    have h00 := congrFun (congrFun h0 0) 0
    have h11 := congrFun (congrFun h0 1) 1
    simp only [DiagonalizedCMField.emb, diag2, F.hAct₁, F.hAct₂, hNe, ↓reduceIte,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add] at h00 h11
    have hr00 : R 0 0 = 0 := by
      have hmul : R 0 0 * (F.emb₁ F.c₀ - F.emb₂ F.c₀) = 0 := by linear_combination h00
      exact (mul_eq_zero.mp hmul).resolve_right hDiff
    have hr11 : R 1 1 = 0 := by
      have hmul : R 1 1 * (F.emb₂ F.c₀ - F.emb₁ F.c₀) = 0 := by linear_combination h11
      exact (mul_eq_zero.mp hmul).resolve_right hDiff'
    have hReq : R = antiDiag2 (R 0 1) (R 1 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [antiDiag2, hr00, hr11]
    refine ⟨hr00, hr11, hReq, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hr00, hr11]
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hr00, hr11]
    · rw [sq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, diag2, hr00, hr11, mul_comm]
    · intro c
      rw [sq, sq, Matrix.mul_assoc, hComm c, ← Matrix.mul_assoc, hComm (a • c),
        Matrix.mul_assoc, mul_smul]
  have hQuat : ∀ (a : G) (z w : ℂ), IsUnitQuat z w →
      CommutesWithGaloisEndo F.emb a (unitQuatMat z w) → F.ε a = -1 →
        z = 0 ∧ (unitQuatMat z w) ^ 2 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro a z w hU hComm hEps
    obtain ⟨h00, _, _, _, _, hsq, _⟩ := hAnti a (unitQuatMat z w) hComm hEps
    have hz : z = 0 := by
      simpa [unitQuatMat] using h00
    refine ⟨hz, ?_⟩
    have hw : Complex.normSq w = 1 := by
      have h1 : Complex.normSq z + Complex.normSq w = 1 := hU
      rw [hz, map_zero, zero_add] at h1
      exact h1
    have hprod : w * (-star w) = -1 := by
      have hmul : w * star w = (Complex.normSq w : ℂ) := Complex.mul_conj w
      rw [hw] at hmul
      calc w * (-star w) = -(w * star w) := by ring
        _ = -((1 : ℝ) : ℂ) := by rw [hmul]
        _ = -1 := by simp
    rw [hsq]
    have h01 : unitQuatMat z w 0 1 = w := by simp [unitQuatMat]
    have h10 : unitQuatMat z w 1 0 = -star w := by simp [unitQuatMat]
    rw [h01, h10, hprod]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag2]
  have hConj : ∀ (x : G) (X Xinv : Matrix (Fin 2) (Fin 2) ℂ) (μ₀ μ₁ : ℂ),
      Xinv * X = 1 → X * Xinv = 1 →
      CommutesWithGaloisEndo F.emb x X →
      Xinv * diag2 μ₀ μ₁ * X =
        if F.ε x = 1 then diag2 μ₀ μ₁ else diag2 μ₁ μ₀ := by
    intro x X Xinv μ₀ μ₁ hLX hRX hComm
    rcases int_units_eq_one_or_neg_one (F.ε x) with h1 | hm1
    · simp only [h1, ↓reduceIte]
      obtain ⟨_, _, hXeq⟩ := hDiag x X hComm h1
      have hCommD : diag2 μ₀ μ₁ * X = X * diag2 μ₀ μ₁ := by
        rw [hXeq]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [diag2, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      calc Xinv * diag2 μ₀ μ₁ * X = Xinv * (diag2 μ₀ μ₁ * X) := by rw [Matrix.mul_assoc]
        _ = Xinv * (X * diag2 μ₀ μ₁) := by rw [hCommD]
        _ = (Xinv * X) * diag2 μ₀ μ₁ := by rw [← Matrix.mul_assoc]
        _ = diag2 μ₀ μ₁ := by rw [hLX, Matrix.one_mul]
    · have hNe : F.ε x ≠ 1 := by rw [hm1]; decide
      simp only [hNe, ↓reduceIte]
      obtain ⟨_, _, hXeq, _, _, _, _⟩ := hAnti x X hComm hm1
      have hSwapD : diag2 μ₀ μ₁ * X = X * diag2 μ₁ μ₀ := by
        rw [hXeq]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [diag2, antiDiag2, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      calc Xinv * diag2 μ₀ μ₁ * X = Xinv * (diag2 μ₀ μ₁ * X) := by rw [Matrix.mul_assoc]
        _ = Xinv * (X * diag2 μ₁ μ₀) := by rw [hSwapD]
        _ = (Xinv * X) * diag2 μ₁ μ₀ := by rw [← Matrix.mul_assoc]
        _ = diag2 μ₁ μ₀ := by rw [hLX, Matrix.one_mul]
  refine ⟨hDiag, hAnti, hQuat, hConj, ?_⟩
  intro x X Xinv z hLX hRX hz hComm
  rw [hConj x X Xinv z (star z) hLX hRX hComm]
  rcases int_units_eq_one_or_neg_one (F.ε x) with h1 | hm1
  · simp [h1, diag2]
  · have hNe : F.ε x ≠ 1 := by rw [hm1]; decide
    have hIte : (if F.ε x = 1 then diag2 z (star z) else diag2 (star z) z) = diag2 (star z) z := by
      simp [hNe]
    rw [hIte]
    simp only [diag2, hm1, Units.val_neg, Units.val_one, zpow_neg_one]
    have hnormSq : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, hz, one_pow]
    have hmul : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj, hnormSq]; simp
    exact eq_inv_of_mul_eq_one_right hmul

/-- Special-fibre centralizer dimension saturation (Proposition 2.1 proof):
for a faithful `ℂ`-linear Tate-plane representation `ℂ ⊗[ℚ] C_ret ↪ (Fin d_E → M₂(ℂ))`
whose image commutes with `diag(z₁ k, z₂ k)` (`z₁ k ≠ z₂ k`) at every `k : Fin d_E`,
the `ℚ`-dimension of `C_ret` is at most `2 * d_E`; hence any `ℚ`-subspace `M_sub ≤ C_ret`
of dimension `2 * d_E` equals all of `C_ret` (identifying `M_sub` with a quadratic CM field is
external to this record). -/
theorem proposition_2_1_special_fibre_centralizer_eq (S : SpecialFibreCentralizerData) :
    Module.finrank ℚ S.C_ret ≤ 2 * S.d_E ∧ S.M_sub = ⊤ := by
  let diagSub : Submodule ℂ (Fin S.d_E → Matrix (Fin 2) (Fin 2) ℂ) :=
    { carrier := {A | ∀ k : Fin S.d_E, A k 0 1 = 0 ∧ A k 1 0 = 0}
      add_mem' := fun ha hb k => by
        simp [Pi.add_apply, (ha k).1, (hb k).1, (ha k).2, (hb k).2]
      zero_mem' := fun _ => ⟨rfl, rfl⟩
      smul_mem' := fun r _ ha k => by
        simp [Pi.smul_apply, (ha k).1, (ha k).2] }
  have hRangeLe : LinearMap.range S.tateRep ≤ diagSub := by
    rintro _ ⟨x, rfl⟩ k
    have h0 := S.hCommDiag x k
    have h01 := congrFun (congrFun h0 0) 1
    have h10 := congrFun (congrFun h0 1) 0
    simp only [diag2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add] at h01 h10
    have hDiff : S.z₁ k - S.z₂ k ≠ 0 := sub_ne_zero.mpr (S.hSep k)
    have hDiff' : S.z₂ k - S.z₁ k ≠ 0 := sub_ne_zero.mpr (S.hSep k).symm
    refine ⟨?_, ?_⟩
    · have hm : S.tateRep x k 0 1 * (S.z₂ k - S.z₁ k) = 0 := by linear_combination h01
      exact (mul_eq_zero.mp hm).resolve_right hDiff'
    · have hm : S.tateRep x k 1 0 * (S.z₁ k - S.z₂ k) = 0 := by linear_combination h10
      exact (mul_eq_zero.mp hm).resolve_right hDiff
  let diagEquiv : diagSub ≃ₗ[ℂ] (Fin S.d_E → Fin 2 → ℂ) :=
    { toFun := fun A k i => A.1 k i i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v =>
        ⟨fun k => diag2 (v k 0) (v k 1), fun _ => ⟨rfl, rfl⟩⟩
      left_inv := fun A => by
        ext k i j
        fin_cases i <;> fin_cases j
        · rfl
        · exact (A.2 k).1.symm
        · exact (A.2 k).2.symm
        · rfl
      right_inv := fun v => by
        ext k i
        fin_cases i <;> rfl }
  have hDiagFinrank : Module.finrank ℂ diagSub = 2 * S.d_E := by
    rw [diagEquiv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Module.finrank_pi, Fintype.card_fin]
    ring
  have hBaseFinrank : Module.finrank ℂ (ℂ ⊗[ℚ] S.C_ret) = Module.finrank ℚ S.C_ret := by
    let b := Module.finBasis ℚ S.C_ret
    let bC := b.baseChange ℂ
    rw [Module.finrank_eq_card_basis bC, Fintype.card_fin]
  have hRangeFinrank : Module.finrank ℂ (LinearMap.range S.tateRep) =
      Module.finrank ℂ (ℂ ⊗[ℚ] S.C_ret) :=
    LinearMap.finrank_range_of_inj S.hTateInj
  have hLe : Module.finrank ℚ S.C_ret ≤ 2 * S.d_E := by
    rw [← hBaseFinrank, ← hRangeFinrank, ← hDiagFinrank]
    exact Submodule.finrank_mono hRangeLe
  refine ⟨hLe, ?_⟩
  have hEq : Module.finrank ℚ S.M_sub = Module.finrank ℚ S.C_ret := by
    have hMLe : Module.finrank ℚ S.M_sub ≤ Module.finrank ℚ S.C_ret := Submodule.finrank_le _
    have hMD := S.hMDim
    omega
  exact Submodule.eq_top_of_finrank_eq hEq

/-- Two semisimple (diagonalizable over `ℂ`) `2 × 2` matrices with equal determinant and
equal trace (i.e., identical characteristic polynomial) are conjugate in `GL₂(ℂ)`. -/
theorem sl2_conjugate_of_trace_eq_of_semisimple
    (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hDetEq : A.det = B.det) (hTrEq : Matrix.trace A = Matrix.trace B)
    (hDiagA : ∃ (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (α₁ α₂ : ℂ),
      A = (P : Matrix (Fin 2) (Fin 2) ℂ) * diag2 α₁ α₂ * P.inv)
    (hDiagB : ∃ (Q : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (β₁ β₂ : ℂ),
      B = (Q : Matrix (Fin 2) (Fin 2) ℂ) * diag2 β₁ β₂ * Q.inv) :
    ∃ C : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      A = (C : Matrix (Fin 2) (Fin 2) ℂ) * B * C.inv := by
  rcases hDiagA with ⟨P, α₁, α₂, rfl⟩
  rcases hDiagB with ⟨Q, β₁, β₂, rfl⟩
  have hDetDiag : ∀ (u v : ℂ), (diag2 u v).det = u * v := fun u v => by
    simp [diag2, Matrix.det_fin_two_of]
  have hTrDiag : ∀ (u v : ℂ), Matrix.trace (diag2 u v) = u + v := fun u v => by
    simp [diag2, Matrix.trace_fin_two]
  have hDetConj : ∀ (U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (M : Matrix (Fin 2) (Fin 2) ℂ),
      ((U : Matrix (Fin 2) (Fin 2) ℂ) * M * U.inv).det = M.det := by
    intro U M
    have h1 : ((U : Matrix (Fin 2) (Fin 2) ℂ) * U.inv).det = 1 := by
      rw [U.val_inv, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul]
    rw [Matrix.det_mul] at h1
    calc (U : Matrix (Fin 2) (Fin 2) ℂ).det * M.det * U.inv.det
        = ((U : Matrix (Fin 2) (Fin 2) ℂ).det * U.inv.det) * M.det := by ring
      _ = M.det := by rw [h1, one_mul]
  have hTrConj : ∀ (U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (M : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.trace ((U : Matrix (Fin 2) (Fin 2) ℂ) * M * U.inv) =
        Matrix.trace M := by
    intro U M
    rw [Matrix.trace_mul_cycle, U.inv_val, Matrix.one_mul]
  rw [hDetConj, hDetConj, hDetDiag, hDetDiag] at hDetEq
  rw [hTrConj, hTrConj, hTrDiag, hTrDiag] at hTrEq
  have hQuad : (α₁ - β₁) * (α₁ - β₂) = 0 := by
    linear_combination α₁ * hTrEq - hDetEq
  rcases mul_eq_zero.mp hQuad with h1 | h2
  · have hα₁ : α₁ = β₁ := sub_eq_zero.mp h1
    have hα₂ : α₂ = β₂ := by linear_combination hTrEq - hα₁
    subst hα₁; subst hα₂
    refine ⟨P * Q⁻¹, ?_⟩
    change (P : Matrix (Fin 2) (Fin 2) ℂ) * diag2 α₁ α₂ * P.inv =
      ((P : Matrix (Fin 2) (Fin 2) ℂ) * Q.inv) *
        ((Q : Matrix (Fin 2) (Fin 2) ℂ) * diag2 α₁ α₂ * Q.inv) *
        ((Q : Matrix (Fin 2) (Fin 2) ℂ) * P.inv)
    calc (P : Matrix (Fin 2) (Fin 2) ℂ) * diag2 α₁ α₂ * P.inv
        = (P : Matrix (Fin 2) (Fin 2) ℂ) * (Q.inv * (Q : Matrix (Fin 2) (Fin 2) ℂ)) *
            diag2 α₁ α₂ * (Q.inv * (Q : Matrix (Fin 2) (Fin 2) ℂ)) * P.inv := by
            rw [Q.inv_val, Matrix.mul_one, Matrix.mul_one]
      _ = ((P : Matrix (Fin 2) (Fin 2) ℂ) * Q.inv) *
            ((Q : Matrix (Fin 2) (Fin 2) ℂ) * diag2 α₁ α₂ * Q.inv) *
            ((Q : Matrix (Fin 2) (Fin 2) ℂ) * P.inv) := by
            simp only [Matrix.mul_assoc]
  · have hα₁ : α₁ = β₂ := sub_eq_zero.mp h2
    have hα₂ : α₂ = β₁ := by linear_combination hTrEq - hα₁
    subst hα₁; subst hα₂
    have hJsq : antiDiag2 1 1 * antiDiag2 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [antiDiag2, Matrix.mul_apply, Fin.sum_univ_two]
    let J : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨antiDiag2 1 1, antiDiag2 1 1, hJsq, hJsq⟩
    have hSwap : diag2 α₁ α₂ = (J : Matrix (Fin 2) (Fin 2) ℂ) * diag2 α₂ α₁ * J.inv := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J, diag2, antiDiag2, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨P * J * Q⁻¹, ?_⟩
    change (P : Matrix (Fin 2) (Fin 2) ℂ) * diag2 α₁ α₂ * P.inv =
      ((P : Matrix (Fin 2) (Fin 2) ℂ) * (J : Matrix (Fin 2) (Fin 2) ℂ) * Q.inv) *
        ((Q : Matrix (Fin 2) (Fin 2) ℂ) * diag2 α₂ α₁ * Q.inv) *
        ((Q : Matrix (Fin 2) (Fin 2) ℂ) * (J.inv * P.inv))
    calc (P : Matrix (Fin 2) (Fin 2) ℂ) * diag2 α₁ α₂ * P.inv
        = (P : Matrix (Fin 2) (Fin 2) ℂ) *
            ((J : Matrix (Fin 2) (Fin 2) ℂ) * diag2 α₂ α₁ * J.inv) * P.inv := by rw [hSwap]
      _ = (P : Matrix (Fin 2) (Fin 2) ℂ) * (J : Matrix (Fin 2) (Fin 2) ℂ) *
            (Q.inv * (Q : Matrix (Fin 2) (Fin 2) ℂ)) *
            diag2 α₂ α₁ * (Q.inv * (Q : Matrix (Fin 2) (Fin 2) ℂ)) *
            J.inv * P.inv := by
            rw [Q.inv_val, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((P : Matrix (Fin 2) (Fin 2) ℂ) * (J : Matrix (Fin 2) (Fin 2) ℂ) * Q.inv) *
            ((Q : Matrix (Fin 2) (Fin 2) ℂ) * diag2 α₂ α₁ * Q.inv) *
            ((Q : Matrix (Fin 2) (Fin 2) ℂ) * (J.inv * P.inv)) := by
            simp only [Matrix.mul_assoc]

private def orbitUnitProd {G Q : Type*} [Group G] [Group Q] {Δ : Subgroup G}
    (step : (G ⧸ Δ) → Q) (a : G) : ℕ → (G ⧸ Δ) → Q
  | 0, _ => 1
  | k + 1, y => step (a ^ k • y) * orbitUnitProd step a k y

private lemma orbitUnitProd_coe {G : Type*} [Group G] {Δ : Subgroup G} {n : ℕ}
    (step : (G ⧸ Δ) → (Matrix (Fin n) (Fin n) ℂ)ˣ) (a : G) (k : ℕ) (y : G ⧸ Δ) :
    ((orbitUnitProd step a k y : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) =
      orbitMatrixProd (fun z => (step z : Matrix (Fin n) (Fin n) ℂ)) a k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [orbitUnitProd, orbitMatrixProd, Units.val_mul, ih]

/-- Coherent cycle conjugator construction (Proposition 2.1 non-CM step transport):
given a finite cycle partition `P : CosetOrbitPartition G Δ a`, invertible step matrices
`stepH, stepK : (G ⧸ Δ) → GL(n, ℂ)`, and ONE first-return conjugator `C₀(y₀) ∈ GL(n, ℂ)` at
each cycle representative `y₀ ∈ P.reps`, constructs a coherent conjugator `conjMat : (G ⧸ Δ) → GL(n, ℂ)`
around every finite cycle such that `stepH y = conjMat (a • y) * stepK y * (conjMat y)⁻¹`
for EVERY coset `y : G ⧸ Δ`. -/
theorem coherent_cycle_conjugator_of_first_return_conj
    {G : Type*} [Group G] (Δ : Subgroup G) [Finite (G ⧸ Δ)] [DecidablePred (· ∈ Δ)]
    {n : ℕ} (a : G) (P : CosetOrbitPartition G Δ a)
    (stepH stepK : (G ⧸ Δ) → (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hFirstRet : ∀ y₀ ∈ P.reps,
      ∃ C₀ : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        orbitMatrixProd (fun y => (stepH y : Matrix (Fin n) (Fin n) ℂ)) a (P.resDeg y₀) y₀ =
          (C₀ : Matrix (Fin n) (Fin n) ℂ) *
          orbitMatrixProd (fun y => (stepK y : Matrix (Fin n) (Fin n) ℂ)) a (P.resDeg y₀) y₀ *
          C₀.inv) :
    ∃ conjMat : (G ⧸ Δ) → (Matrix (Fin n) (Fin n) ℂ)ˣ,
      ∀ y : G ⧸ Δ,
        (stepH y : Matrix (Fin n) (Fin n) ℂ) =
          (conjMat (a • y) : Matrix (Fin n) (Fin n) ℂ) *
          (stepK y : Matrix (Fin n) (Fin n) ℂ) *
          (conjMat y).inv := by
  classical
  have hIter : ∀ (m : ℕ) (q : G ⧸ Δ), (fun x : G ⧸ Δ => a • x)^[m] q = a ^ m • q := by
    intro m q
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
  have hPerPos : ∀ y₀ : G ⧸ Δ, 0 < P.resDeg y₀ := by
    intro y₀
    let step : (G ⧸ Δ) → (G ⧸ Δ) := fun q => a • q
    have hbij : Function.Bijective step := (MulAction.toPerm a).bijective
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => step^[m] y₀)
    have hex : ∃ m > 0, step^[m] y₀ = y₀ := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨j - i, by omega, ?_⟩
        have h1 : step^[i] (step^[j - i] y₀) = step^[i] y₀ := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq.symm]
        exact (hbij.1.iterate i) h1
      · refine ⟨i - j, by omega, ?_⟩
        have h1 : step^[j] (step^[i - j] y₀) = step^[j] y₀ := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, heq]
        exact (hbij.1.iterate j) h1
    exact Function.minimalPeriod_pos_of_mem_periodicPts hex
  have hPerFix : ∀ y₀ : G ⧸ Δ, a ^ (P.resDeg y₀) • y₀ = y₀ := by
    intro y₀
    rw [← hIter]
    exact Function.iterate_minimalPeriod
  have hPowMod : ∀ (y₀ : G ⧸ Δ) (k : ℕ), a ^ k • y₀ = a ^ (k % P.resDeg y₀) • y₀ := by
    intro y₀ k
    have hdiv : P.resDeg y₀ * (k / P.resDeg y₀) + k % P.resDeg y₀ = k := Nat.div_add_mod k (P.resDeg y₀)
    have hmul : ∀ m : ℕ, a ^ (P.resDeg y₀ * m) • y₀ = y₀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, pow_add, mul_smul, hPerFix y₀, ih]
    conv_lhs => rw [← hdiv, add_comm, pow_add, mul_smul, hmul]
  have hRepExists : ∀ y : G ⧸ Δ, ∃ y₀ ∈ P.reps, ∃ r : ℕ, r < P.resDeg y₀ ∧ a ^ r • y₀ = y := by
    intro y
    obtain ⟨y₀, hy₀, k, hk⟩ := P.hCover y
    refine ⟨y₀, hy₀, k % P.resDeg y₀, Nat.mod_lt k (hPerPos y₀), ?_⟩
    rw [← hPowMod y₀ k, hk]
  have hRepUnique : ∀ (y₀ y₁ : G ⧸ Δ), y₀ ∈ P.reps → y₁ ∈ P.reps →
      ∀ (r₀ r₁ : ℕ), r₀ < P.resDeg y₀ → r₁ < P.resDeg y₁ →
        a ^ r₀ • y₀ = a ^ r₁ • y₁ → y₀ = y₁ ∧ r₀ = r₁ := by
    intro y₀ y₁ hy₀ hy₁ r₀ r₁ hr₀ hr₁ heq
    have hyEq : y₀ = y₁ := by
      have hstep : a ^ (P.resDeg y₁ - r₁ + r₀) • y₀ = y₁ := by
        rw [pow_add, mul_smul, heq, ← mul_smul, ← pow_add, Nat.sub_add_cancel hr₁.le, hPerFix y₁]
      exact P.hDisj y₀ hy₀ y₁ hy₁ _ hstep
    subst hyEq
    refine ⟨rfl, ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiff : (fun q : G ⧸ Δ => a • q)^[r₁ - r₀] y₀ = y₀ := by
        have ha : (fun q : G ⧸ Δ => a • q)^[r₀] ((fun q => a • q)^[r₁ - r₀] y₀) =
            (fun q : G ⧸ Δ => a • q)^[r₀] y₀ := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, hIter, hIter]
          exact heq.symm
        exact ((MulAction.toPerm a).bijective.1.iterate r₀) ha
      have hle := Nat.le_of_dvd (by omega) (Function.IsPeriodicPt.minimalPeriod_dvd hdiff)
      have : P.resDeg y₀ ≤ r₁ - r₀ := hle
      omega
    · have hdiff : (fun q : G ⧸ Δ => a • q)^[r₀ - r₁] y₀ = y₀ := by
        have ha : (fun q : G ⧸ Δ => a • q)^[r₁] ((fun q => a • q)^[r₀ - r₁] y₀) =
            (fun q : G ⧸ Δ => a • q)^[r₁] y₀ := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, hIter, hIter]
          exact heq
        exact ((MulAction.toPerm a).bijective.1.iterate r₁) ha
      have hle := Nat.le_of_dvd (by omega) (Function.IsPeriodicPt.minimalPeriod_dvd hdiff)
      have : P.resDeg y₀ ≤ r₀ - r₁ := hle
      omega
  let baseC : ∀ y₀ : G ⧸ Δ, (Matrix (Fin n) (Fin n) ℂ)ˣ := fun y₀ =>
    if hy₀ : y₀ ∈ P.reps then (hFirstRet y₀ hy₀).choose else 1
  have hBaseCUnit : ∀ y₀ ∈ P.reps,
      orbitUnitProd stepH a (P.resDeg y₀) y₀ =
        baseC y₀ * orbitUnitProd stepK a (P.resDeg y₀) y₀ * (baseC y₀)⁻¹ := by
    intro y₀ hy₀
    apply Units.ext
    simp only [Units.val_mul, orbitUnitProd_coe, baseC, hy₀, ↓reduceDIte]
    exact (hFirstRet y₀ hy₀).choose_spec
  let repOf : (G ⧸ Δ) → G ⧸ Δ := fun y => (hRepExists y).choose
  let posOf : (G ⧸ Δ) → ℕ := fun y => (hRepExists y).choose_spec.2.choose
  have hRepMem : ∀ y, repOf y ∈ P.reps := fun y => (hRepExists y).choose_spec.1
  have hPosLt : ∀ y, posOf y < P.resDeg (repOf y) := fun y => (hRepExists y).choose_spec.2.choose_spec.1
  have hRepEq : ∀ y, a ^ (posOf y) • repOf y = y := fun y => (hRepExists y).choose_spec.2.choose_spec.2
  let conjMat : (G ⧸ Δ) → (Matrix (Fin n) (Fin n) ℂ)ˣ := fun y =>
    orbitUnitProd stepH a (posOf y) (repOf y) * baseC (repOf y) *
      (orbitUnitProd stepK a (posOf y) (repOf y))⁻¹
  refine ⟨conjMat, fun y => ?_⟩
  have hUnitEq : stepH y = conjMat (a • y) * stepK y * (conjMat y)⁻¹ := by
    set y₀ := repOf y
    set r := posOf y
    have hy₀ : y₀ ∈ P.reps := hRepMem y
    have hr : r < P.resDeg y₀ := hPosLt y
    have hy : a ^ r • y₀ = y := hRepEq y
    have hay : a • y = a ^ (r + 1) • y₀ := by
      rw [← hy, ← mul_smul, pow_succ']
    by_cases hlt : r + 1 < P.resDeg y₀
    · have hUniq := hRepUnique (repOf (a • y)) y₀ (hRepMem (a • y)) hy₀
        (posOf (a • y)) (r + 1) (hPosLt (a • y)) hlt ((hRepEq (a • y)).trans hay)
      have hC_next : conjMat (a • y) =
          (stepH y * orbitUnitProd stepH a r y₀) * baseC y₀ *
            (stepK y * orbitUnitProd stepK a r y₀)⁻¹ := by
        dsimp only [conjMat]
        rw [hUniq.1, hUniq.2]
        simp only [orbitUnitProd, hy]
      have hCy : conjMat y =
          orbitUnitProd stepH a r y₀ * baseC y₀ * (orbitUnitProd stepK a r y₀)⁻¹ := rfl
      rw [hC_next, hCy]
      group
    · have hEqF : r + 1 = P.resDeg y₀ := by omega
      have hay0 : a • y = a ^ 0 • y₀ := by
        rw [hay, hEqF, hPerFix y₀, pow_zero, one_smul]
      have hUniq := hRepUnique (repOf (a • y)) y₀ (hRepMem (a • y)) hy₀
        (posOf (a • y)) 0 (hPosLt (a • y)) (hPerPos y₀) ((hRepEq (a • y)).trans hay0)
      have hC_next : conjMat (a • y) = baseC y₀ := by
        dsimp only [conjMat]
        rw [hUniq.1, hUniq.2]
        simp [orbitUnitProd]
      rw [hC_next]
      dsimp only [conjMat]
      have hK_succ : stepK y * orbitUnitProd stepK a r y₀ = orbitUnitProd stepK a (P.resDeg y₀) y₀ := by
        rw [← hEqF, orbitUnitProd, hy]
      have hH_succ : stepH y * orbitUnitProd stepH a r y₀ = orbitUnitProd stepH a (P.resDeg y₀) y₀ := by
        rw [← hEqF, orbitUnitProd, hy]
      have hFR := hBaseCUnit y₀ hy₀
      calc stepH y
          = (stepH y * orbitUnitProd stepH a r y₀) * (orbitUnitProd stepH a r y₀)⁻¹ := by group
        _ = orbitUnitProd stepH a (P.resDeg y₀) y₀ * (orbitUnitProd stepH a r y₀)⁻¹ := by rw [hH_succ]
        _ = baseC y₀ * orbitUnitProd stepK a (P.resDeg y₀) y₀ * (baseC y₀)⁻¹ *
              (orbitUnitProd stepH a r y₀)⁻¹ := by rw [hFR]
        _ = baseC y₀ * (stepK y * orbitUnitProd stepK a r y₀) * (baseC y₀)⁻¹ *
              (orbitUnitProd stepH a r y₀)⁻¹ := by rw [hK_succ]
        _ = baseC y₀ * stepK y *
              (orbitUnitProd stepH a r y₀ * baseC y₀ * (orbitUnitProd stepK a r y₀)⁻¹)⁻¹ := by group
  simpa [Units.val_mul] using congrArg Units.val hUnitEq

/-- Bridge B1 main theorem: constructs a full `CliffordOrbitContext Place` from
`MarkedCliffordTransportContext Place` — deriving:
1. `hStepConj` by constructing one coherent cycle conjugator `conjMat` around each finite cycle
   via `coherent_cycle_conjugator_of_first_return_conj` (without identifying `stepK` with a
   crossing arrow `r1`);
2. `hFirstReturnCMAgree` by first proving `baseRetEndo o v y i ∈ (specCent i).M_sub` via
   `proposition_2_1_special_fibre_centralizer_eq`, so both marked evaluations `evalH`/`evalK`
   restrict to `(cmDiag i).emb` on the same element of `M_sub`, and then transporting ordered
   eigenvalues by `CommutesWithGaloisEndo` coset-lift conjugation. -/
noncomputable def markedCliffordTransport_toClifford {Place : Type}
    (T : MarkedCliffordTransportContext Place) : CliffordOrbitContext Place :=
  let hConj := fun (o : Fin T.numOrbits) (v : Place) =>
    letI : Fintype (T.signTorus.GD ⧸ T.stab o) := Fintype.ofFinite _
    coherent_cycle_conjugator_of_first_return_conj (T.stab o) (T.frobLabel v)
      (T.orbitPart o v) (T.stepHUnit o v) (T.stepKUnit o v) (T.hFirstReturnConj o v)
  let conjU : ∀ (o : Fin T.numOrbits) (v : Place),
      (T.signTorus.GD ⧸ T.stab o) → (Matrix (Fin (T.nonCMDim o)) (Fin (T.nonCMDim o)) ℂ)ˣ :=
    fun o v => (hConj o v).choose
  { signTorus := T.signTorus
    frobLabel := T.frobLabel
    numOrbits := T.numOrbits
    stab := T.stab
    instDecMemStab := T.instDecMemStab
    lam := T.lam
    hStabSub := T.hStabSub
    nLift := T.nLift
    hNLiftMap := T.hNLiftMap
    hNLiftSurv := T.hNLiftSurv
    nonCMDim := T.nonCMDim
    stepK := fun o v y => (T.stepKUnit o v y : Matrix (Fin (T.nonCMDim o)) (Fin (T.nonCMDim o)) ℂ)
    stepH := fun o v y => (T.stepHUnit o v y : Matrix (Fin (T.nonCMDim o)) (Fin (T.nonCMDim o)) ℂ)
    hStepKUnitary := T.hStepKUnitary
    conjMat := fun o v y => (conjU o v y : Matrix (Fin (T.nonCMDim o)) (Fin (T.nonCMDim o)) ℂ)
    conjMatInv := fun o v y => (conjU o v y).inv
    hConjInv := fun o v y => (conjU o v y).val_inv
    hConjInv' := fun o v y => (conjU o v y).inv_val
    hStepConj := fun o v y => (hConj o v).choose_spec y
    stepEK := T.stepEK
    stepEH := T.stepEH
    hStepEKUnit := T.hStepEKUnit
    hStepEHUnit := T.hStepEHUnit
    hFirstReturnCMAgree := fun o v y i hSurv => by
      rw [T.hOrbitProdH o v y i hSurv, T.hOrbitProdK o v y i hSurv]
      -- Step 1: Derive membership baseRetEndo ∈ (specCent i).M_sub from special-fibre centralizer saturation
      have hMTop : (T.specCent i).M_sub = ⊤ :=
        (proposition_2_1_special_fibre_centralizer_eq (T.specCent i)).2
      have hMemM : T.baseRetEndo o v y i ∈ (T.specCent i).M_sub := by
        rw [hMTop]; trivial
      let cM : (T.specCent i).M_sub := ⟨T.baseRetEndo o v y i, hMemM⟩
      have hEqH : T.evalH i (T.baseRetEndo o v y i) = (T.cmDiag i).emb cM :=
        T.hEvalHOnM i cM
      have hEqK : T.evalK i (T.baseRetEndo o v y i) = (T.cmDiag i).emb cM :=
        T.hEvalKOnM i cM
      rw [hEqH, hEqK]
      -- Step 2: Transport the same diagonalized CM element cM across coset lifts via CommutesWithGaloisEndo
      have hScaleDiag :
          T.baseScale o v y i • (T.cmDiag i).emb cM =
            diag2 (T.baseScale o v y i * (T.cmDiag i).emb₁ cM)
                  (T.baseScale o v y i * (T.cmDiag i).emb₂ cM) := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [DiagonalizedCMField.emb, diag2]
      rw [hScaleDiag]
      have hB1 := (proposition_2_1_ordered_line_transport_bridge (T.cmDiag i)).2.2.2.1
      have hH := hB1 (Quotient.out y)
        (T.cmLiftH o v y i : Matrix (Fin 2) (Fin 2) ℂ)
        (T.cmLiftH o v y i).inv
        (T.baseScale o v y i * (T.cmDiag i).emb₁ cM)
        (T.baseScale o v y i * (T.cmDiag i).emb₂ cM)
        (T.cmLiftH o v y i).inv_val
        (T.cmLiftH o v y i).val_inv
        (T.hCMLiftHComm o v y i)
      have hK := hB1 (Quotient.out y)
        (T.cmLiftK o v y i : Matrix (Fin 2) (Fin 2) ℂ)
        (T.cmLiftK o v y i).inv
        (T.baseScale o v y i * (T.cmDiag i).emb₁ cM)
        (T.baseScale o v y i * (T.cmDiag i).emb₂ cM)
        (T.cmLiftK o v y i).inv_val
        (T.cmLiftK o v y i).val_inv
        (T.hCMLiftKComm o v y i)
      rw [hH, hK]
    rhoDim := T.rhoDim
    rho := T.rho
    isTrivialBType := T.isTrivialBType
    instDecTriv := T.instDecTriv }

/-- Bridge B1 corollary: `MarkedCliffordTransportContext` immediately yields simultaneous
first-return & all-power trace equality `traceH v j = traceK v j` via
`markedCliffordTransport_toClifford`. -/
theorem proposition_2_1_marked_clifford_transport_bridge {Place : Type}
    (T : MarkedCliffordTransportContext Place) :
    let C := markedCliffordTransport_toClifford T
    (∀ o v y, C.stepH o v y = C.conjMat o v (C.frobLabel v • y) * C.stepK o v y * C.conjMatInv o v y) ∧
    (∀ o v y i, (∀ g ∈ C.signTorus.stabilizer (C.lam o), C.signTorus.ε i g = 1) →
      orbitScalarProd (fun z => C.stepEH o v z i) (C.frobLabel v)
        (C.firstReturnPeriod o v y) y =
      orbitScalarProd (fun z => C.stepEK o v z i) (C.frobLabel v)
        (C.firstReturnPeriod o v y) y) :=
  ⟨fun o v y => (markedCliffordTransport_toClifford T).hStepConj o v y,
   fun o v y i hSurv => (markedCliffordTransport_toClifford T).hFirstReturnCMAgree o v y i hSurv⟩

/-- Defs-only wrapper of Bridge B1 for `Paper.Statements`. -/
theorem proposition_2_1_marked_clifford_transport_bridge_export {Place : Type}
    (T : MarkedCliffordTransportContext Place) :
    (∃ (conjMat conjMatInv : ∀ o, Place → (T.signTorus.GD ⧸ T.stab o) →
        Matrix (Fin (T.nonCMDim o)) (Fin (T.nonCMDim o)) ℂ),
      (∀ o v y, conjMat o v y * conjMatInv o v y = 1) ∧
      (∀ o v y, conjMatInv o v y * conjMat o v y = 1) ∧
      (∀ o v y, (T.stepHUnit o v y : Matrix (Fin (T.nonCMDim o)) (Fin (T.nonCMDim o)) ℂ) =
        conjMat o v (T.frobLabel v • y) *
          (T.stepKUnit o v y : Matrix (Fin (T.nonCMDim o)) (Fin (T.nonCMDim o)) ℂ) *
          conjMatInv o v y)) ∧
    (∀ o v y i, (∀ g ∈ T.signTorus.stabilizer (T.lam o), T.signTorus.ε i g = 1) →
      orbitScalarProd (fun z => T.stepEH o v z i) (T.frobLabel v)
        (Function.minimalPeriod (fun q : T.signTorus.GD ⧸ T.stab o => T.frobLabel v • q) y) y =
      orbitScalarProd (fun z => T.stepEK o v z i) (T.frobLabel v)
        (Function.minimalPeriod (fun q : T.signTorus.GD ⧸ T.stab o => T.frobLabel v • q) y) y) :=
  let C := markedCliffordTransport_toClifford T
  ⟨⟨C.conjMat, C.conjMatInv, C.hConjInv, C.hConjInv', C.hStepConj⟩,
   C.hFirstReturnCMAgree⟩

/-! ============================================================================
    BRIDGE B2(a): Theorem 2.2 Distinct-Band Independence -> hSumOutcomeExpectExpand
    ============================================================================ -/

private lemma band_disjoint_of_lag {bandLen : ℝ} (hPos : 0 < bandLen)
    (hLt : bandLen < Real.log 2) {p j : ℕ} (hp : Nat.Prime p) (hj : 1 ≤ j)
    {t : ℝ} (ht : 0 ≤ t) :
    ⌊t / bandLen⌋₊ ≠ ⌊(t + (j : ℝ) * Real.log (p : ℝ)) / bandLen⌋₊ := by
  have hlog2_le : Real.log 2 ≤ (j : ℝ) * Real.log (p : ℝ) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hlogp : Real.log 2 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    calc Real.log 2 = 1 * Real.log 2 := (one_mul _).symm
      _ ≤ (j : ℝ) * Real.log (p : ℝ) :=
        mul_le_mul hj1 hlogp hlog2_pos.le (by positivity)
  have h1 : (⌊t / bandLen⌋₊ : ℝ) + 1 ≤ (t + (j : ℝ) * Real.log (p : ℝ)) / bandLen := by
    have hfl : (⌊t / bandLen⌋₊ : ℝ) ≤ t / bandLen :=
      Nat.floor_le (div_nonneg ht hPos.le)
    have hstep : 1 ≤ ((j : ℝ) * Real.log (p : ℝ)) / bandLen :=
      (one_le_div hPos).mpr (le_trans hLt.le hlog2_le)
    calc (⌊t / bandLen⌋₊ : ℝ) + 1
        ≤ t / bandLen + ((j : ℝ) * Real.log (p : ℝ)) / bandLen := add_le_add hfl hstep
      _ = (t + (j : ℝ) * Real.log (p : ℝ)) / bandLen := (add_div _ _ _).symm
  have hlt : ⌊t / bandLen⌋₊ < ⌊(t + (j : ℝ) * Real.log (p : ℝ)) / bandLen⌋₊ := by
    have hle : ⌊t / bandLen⌋₊ + 1 ≤ ⌊(t + (j : ℝ) * Real.log (p : ℝ)) / bandLen⌋₊ := by
      exact Nat.le_floor (by exact_mod_cast h1)
    omega
  exact hlt.ne

private lemma haar_sum {H : Type} [Group H] (μ : GroupHaarExpectation H)
    {ι : Type*} (s : Finset ι) (f : ι → H → ℝ)
    (hf : ∀ i ∈ s, μ.isInt (f i)) :
    μ.isInt (fun g => ∑ i ∈ s, f i g) ∧
    μ.haar (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, μ.haar (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨?_, ?_⟩
    · simpa using μ.hIntConst 0
    · simpa using μ.hHaarConst 0
  | @insert a s ha ih =>
    have hfa : μ.isInt (f a) := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨?_, ?_⟩
    · simpa [Finset.sum_insert ha] using μ.hIntAdd _ _ hfa hfs.1
    · simpa [Finset.sum_insert ha] using
        (μ.hHaarAdd _ _ hfa hfs.1).trans (congrArg (μ.haar (f a) + ·) hfs.2)

private lemma haar_sub {H : Type} [Group H] (μ : GroupHaarExpectation H)
    {f g : H → ℝ} (hf : μ.isInt f) (hg : μ.isInt g) :
    μ.isInt (fun x => f x - g x) ∧ μ.haar (fun x => f x - g x) = μ.haar f - μ.haar g := by
  have hneg : μ.isInt (fun x => (-1 : ℝ) * g x) := μ.hIntSmul (-1) g hg
  have hadd := μ.hIntAdd f (fun x => (-1 : ℝ) * g x) hf hneg
  have heq : (fun x => f x - g x) = (fun x => f x + (-1 : ℝ) * g x) := by
    funext x; ring
  rw [heq]
  refine ⟨hadd, ?_⟩
  rw [μ.hHaarAdd f _ hf hneg, μ.hHaarSmul (-1) g hg]
  ring

/-- Left-invariant Haar average of every matrix entry of `U` vanishes when `U.fixedSubspace = ⊥`. -/
private lemma haar_matrix_entry_eq_zero {H : Type} [Group H] {d : ℕ}
    (U : UnitaryMatrixRep H d) (hNoInv : U.fixedSubspace = ⊥)
    (μ : GroupHaarExpectation H)
    (hIntRe : ∀ r s : Fin d, μ.isInt (fun g => (U.ρ g r s).re))
    (hIntIm : ∀ r s : Fin d, μ.isInt (fun g => (U.ρ g r s).im))
    (r s : Fin d) :
    μ.haar (fun g => (U.ρ g r s).re) = 0 ∧ μ.haar (fun g => (U.ρ g r s).im) = 0 := by
  let v : Fin d → ℂ := fun i =>
    ⟨μ.haar (fun g => (U.ρ g i s).re), μ.haar (fun g => (U.ρ g i s).im)⟩
  have hvFix : v ∈ U.fixedSubspace := by
    intro h
    funext i
    apply Complex.ext
    · have hReExpr :
          (U.ρ h *ᵥ v) i = ∑ k : Fin d, U.ρ h i k * v k := rfl
      rw [hReExpr, Complex.re_sum]
      have hterm : ∀ k : Fin d,
          (U.ρ h i k * v k).re =
            (U.ρ h i k).re * μ.haar (fun g => (U.ρ g k s).re) +
            (-(U.ρ h i k).im) * μ.haar (fun g => (U.ρ g k s).im) := fun k => by
        simp [v, Complex.mul_re]; ring
      simp_rw [hterm]
      have hIntTerm : ∀ k ∈ (Finset.univ : Finset (Fin d)),
          μ.isInt (fun g => (U.ρ h i k).re * (U.ρ g k s).re +
            (-(U.ρ h i k).im) * (U.ρ g k s).im) := fun k _ =>
        μ.hIntAdd _ _ (μ.hIntSmul _ _ (hIntRe k s)) (μ.hIntSmul _ _ (hIntIm k s))
      have hHaarTerm : ∀ k : Fin d,
          (U.ρ h i k).re * μ.haar (fun g => (U.ρ g k s).re) +
            (-(U.ρ h i k).im) * μ.haar (fun g => (U.ρ g k s).im) =
          μ.haar (fun g => (U.ρ h i k).re * (U.ρ g k s).re +
            (-(U.ρ h i k).im) * (U.ρ g k s).im) := fun k => by
        rw [μ.hHaarAdd _ _ (μ.hIntSmul _ _ (hIntRe k s)) (μ.hIntSmul _ _ (hIntIm k s)),
          μ.hHaarSmul _ _ (hIntRe k s), μ.hHaarSmul _ _ (hIntIm k s)]
      simp_rw [hHaarTerm]
      rw [← (haar_sum μ Finset.univ _ hIntTerm).2]
      have hFunEq :
          (fun g => ∑ k : Fin d, ((U.ρ h i k).re * (U.ρ g k s).re +
            (-(U.ρ h i k).im) * (U.ρ g k s).im)) =
          (fun g => (U.ρ (h * g) i s).re) := by
        funext g
        rw [U.ρ.map_mul, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => by simp [Complex.mul_re]; ring
      rw [hFunEq]
      exact (μ.hLeftInv h (fun g => (U.ρ g i s).re) (hIntRe i s)).2
    · have hImExpr :
          (U.ρ h *ᵥ v) i = ∑ k : Fin d, U.ρ h i k * v k := rfl
      rw [hImExpr, Complex.im_sum]
      have hterm : ∀ k : Fin d,
          (U.ρ h i k * v k).im =
            (U.ρ h i k).re * μ.haar (fun g => (U.ρ g k s).im) +
            (U.ρ h i k).im * μ.haar (fun g => (U.ρ g k s).re) := fun k => by
        simp [v, Complex.mul_im]
      simp_rw [hterm]
      have hIntTerm : ∀ k ∈ (Finset.univ : Finset (Fin d)),
          μ.isInt (fun g => (U.ρ h i k).re * (U.ρ g k s).im +
            (U.ρ h i k).im * (U.ρ g k s).re) := fun k _ =>
        μ.hIntAdd _ _ (μ.hIntSmul _ _ (hIntIm k s)) (μ.hIntSmul _ _ (hIntRe k s))
      have hHaarTerm : ∀ k : Fin d,
          (U.ρ h i k).re * μ.haar (fun g => (U.ρ g k s).im) +
            (U.ρ h i k).im * μ.haar (fun g => (U.ρ g k s).re) =
          μ.haar (fun g => (U.ρ h i k).re * (U.ρ g k s).im +
            (U.ρ h i k).im * (U.ρ g k s).re) := fun k => by
        rw [μ.hHaarAdd _ _ (μ.hIntSmul _ _ (hIntIm k s)) (μ.hIntSmul _ _ (hIntRe k s)),
          μ.hHaarSmul _ _ (hIntIm k s), μ.hHaarSmul _ _ (hIntRe k s)]
      simp_rw [hHaarTerm]
      rw [← (haar_sum μ Finset.univ _ hIntTerm).2]
      have hFunEq :
          (fun g => ∑ k : Fin d, ((U.ρ h i k).re * (U.ρ g k s).im +
            (U.ρ h i k).im * (U.ρ g k s).re)) =
          (fun g => (U.ρ (h * g) i s).im) := by
        funext g
        rw [U.ρ.map_mul, Matrix.mul_apply, Complex.im_sum]
        refine Finset.sum_congr rfl fun k _ => by simp [Complex.mul_im]
      rw [hFunEq]
      exact (μ.hLeftInv h (fun g => (U.ρ g i s).im) (hIntIm i s)).2
  rw [hNoInv, Submodule.mem_bot] at hvFix
  have hvr : v r = 0 := congrFun hvFix r
  exact ⟨congrArg Complex.re hvr, congrArg Complex.im hvr⟩

private lemma entrySignal_linear_decomp {H : Type*} [Group H] {d : ℕ}
    (U : UnitaryMatrixRep H d) (r s : Fin d) (σ : Bool) (α t : ℝ) (g : H) :
    entrySignal U r s σ α t g =
      (if σ then (Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))).im
            else (Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))).re) * (U.ρ g r s).re +
      (if σ then (Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))).re
            else -(Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))).im) * (U.ρ g r s).im := by
  cases σ <;> simp [entrySignal, Complex.mul_re, Complex.mul_im] <;> ring

private lemma haar_entrySignal_eq_zero {H : Type} [Group H] {d : ℕ}
    (U : UnitaryMatrixRep H d) (hNoInv : U.fixedSubspace = ⊥)
    (μ : GroupHaarExpectation H)
    (hIntRe : ∀ r s : Fin d, μ.isInt (fun g => (U.ρ g r s).re))
    (hIntIm : ∀ r s : Fin d, μ.isInt (fun g => (U.ρ g r s).im))
    (r s : Fin d) (σ : Bool) (α t : ℝ) :
    μ.isInt (fun g => entrySignal U r s σ α t g) ∧
    μ.haar (fun g => entrySignal U r s σ α t g) = 0 := by
  let c₁ : ℝ :=
    if σ then (Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))).im
    else (Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))).re
  let c₂ : ℝ :=
    if σ then (Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))).re
    else -(Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))).im
  have hfun : (fun g => entrySignal U r s σ α t g) =
      (fun g => c₁ * (U.ρ g r s).re + c₂ * (U.ρ g r s).im) := by
    funext g; exact entrySignal_linear_decomp U r s σ α t g
  rw [hfun]
  have h1 := μ.hIntSmul c₁ _ (hIntRe r s)
  have h2 := μ.hIntSmul c₂ _ (hIntIm r s)
  refine ⟨μ.hIntAdd _ _ h1 h2, ?_⟩
  rw [μ.hHaarAdd _ _ h1 h2, μ.hHaarSmul c₁ _ (hIntRe r s), μ.hHaarSmul c₂ _ (hIntIm r s)]
  obtain ⟨hRe0, hIm0⟩ := haar_matrix_entry_eq_zero U hNoInv μ hIntRe hIntIm r s
  rw [hRe0, hIm0]
  ring

private lemma deltaPrefixDensity_eq {H : Type*} [Group H] {d : ℕ}
    (U : UnitaryMatrixRep H d) (bandLen eta : ℝ)
    (r s : Fin d) (σ : Bool) (α t : ℝ) (g : H) :
    deltaPrefixDensity U bandLen eta r s σ α t g =
      (eta / 2) * Real.exp (-t / 2) * entrySignal U r s σ α t g := by
  unfold deltaPrefixDensity prefixRetainedDensity
  have hexp : Real.exp (-bandStart bandLen t / 2) * Real.exp (-(t - bandStart bandLen t) / 2) =
      Real.exp (-t / 2) := by
    rw [← Real.exp_add]
    congr 1; ring
  calc (4 * Real.exp (-bandStart bandLen t / 2)) *
        (Real.exp (-(t - bandStart bandLen t) / 2) / 2) *
        (1 / 2 + eta / 4 * entrySignal U r s σ α t g) -
      (4 * Real.exp (-bandStart bandLen t / 2)) *
        (Real.exp (-(t - bandStart bandLen t) / 2) / 2) * (1 / 2 + eta / 4 * 0)
      = (eta / 2) * (Real.exp (-bandStart bandLen t / 2) *
          Real.exp (-(t - bandStart bandLen t) / 2)) * entrySignal U r s σ α t g := by ring
    _ = (eta / 2) * Real.exp (-t / 2) * entrySignal U r s σ α t g := by rw [hexp]

private lemma prefixRetainedDensity_zero_eq (bandLen eta t : ℝ) :
    prefixRetainedDensity (bandStart bandLen t) eta 0 t = Real.exp (-t / 2) := by
  unfold prefixRetainedDensity
  have hexp : Real.exp (-bandStart bandLen t / 2) * Real.exp (-(t - bandStart bandLen t) / 2) =
      Real.exp (-t / 2) := by
    rw [← Real.exp_add]
    congr 1; ring
  calc (4 * Real.exp (-bandStart bandLen t / 2)) *
        (Real.exp (-(t - bandStart bandLen t) / 2) / 2) * (1 / 2 + eta / 4 * 0)
      = Real.exp (-bandStart bandLen t / 2) * Real.exp (-(t - bandStart bandLen t) / 2) := by ring
    _ = Real.exp (-t / 2) := hexp

private lemma sum_quad_delta_eq_trace {H : Type*} [Group H] {d : ℕ}
    (U : UnitaryMatrixRep H d) (bandLen eta α t l : ℝ) (g h : H) :
    (∑ r : Fin d, ∑ s : Fin d, ∑ σ : Bool,
      deltaPrefixDensity U bandLen eta r s σ α t g *
        deltaPrefixDensity U bandLen eta r s σ α (t + l) (g * h)) =
    (eta / 2) ^ 2 * Real.exp (-t / 2) * Real.exp (-(t + l) / 2) *
      (Matrix.trace (U.ρ h) * Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))).re := by
  have hbool : ∀ r s : Fin d,
      (∑ σ : Bool, deltaPrefixDensity U bandLen eta r s σ α t g *
        deltaPrefixDensity U bandLen eta r s σ α (t + l) (g * h)) =
      (eta / 2) ^ 2 * Real.exp (-t / 2) * Real.exp (-(t + l) / 2) *
        (star (U.ρ g r s) * U.ρ (g * h) r s *
          Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))).re := by
    intro r s
    rw [Fintype.sum_bool, deltaPrefixDensity_eq, deltaPrefixDensity_eq,
      deltaPrefixDensity_eq, deltaPrefixDensity_eq]
    have hphase :
        entrySignal U r s true α t g * entrySignal U r s true α (t + l) (g * h) +
        entrySignal U r s false α t g * entrySignal U r s false α (t + l) (g * h) =
        (star (U.ρ g r s) * U.ρ (g * h) r s *
          Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))).re := by
      let z₁ : ℂ := Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ)) * U.ρ g r s
      let z₂ : ℂ := Complex.exp (-((α : ℂ) * Complex.I) * ((t + l : ℝ) : ℂ)) * U.ρ (g * h) r s
      have hre : z₁.im * z₂.im + z₁.re * z₂.re = (star z₁ * z₂).re := by
        simp [Complex.mul_re]; ring
      have hexpConj :
          star (Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))) *
            Complex.exp (-((α : ℂ) * Complex.I) * ((t + l : ℝ) : ℂ)) =
          Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ)) := by
        have hst : star (Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))) =
            Complex.exp (((α : ℂ) * Complex.I) * (t : ℂ)) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp
        rw [hst, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hzprod : star z₁ * z₂ =
          star (U.ρ g r s) * U.ρ (g * h) r s *
            Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ)) := by
        dsimp only [z₁, z₂]
        rw [star_mul']
        calc star (Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))) * star (U.ρ g r s) *
              (Complex.exp (-((α : ℂ) * Complex.I) * ((t + l : ℝ) : ℂ)) * U.ρ (g * h) r s)
            = star (U.ρ g r s) * U.ρ (g * h) r s *
                (star (Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))) *
                  Complex.exp (-((α : ℂ) * Complex.I) * ((t + l : ℝ) : ℂ))) := by ring
          _ = star (U.ρ g r s) * U.ρ (g * h) r s *
                Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ)) := by rw [hexpConj]
      change z₁.im * z₂.im + z₁.re * z₂.re = _
      rw [hre, hzprod]
    calc (eta / 2) * Real.exp (-t / 2) * entrySignal U r s true α t g *
          ((eta / 2) * Real.exp (-(t + l) / 2) * entrySignal U r s true α (t + l) (g * h)) +
         (eta / 2) * Real.exp (-t / 2) * entrySignal U r s false α t g *
          ((eta / 2) * Real.exp (-(t + l) / 2) * entrySignal U r s false α (t + l) (g * h))
        = (eta / 2) ^ 2 * Real.exp (-t / 2) * Real.exp (-(t + l) / 2) *
            (entrySignal U r s true α t g * entrySignal U r s true α (t + l) (g * h) +
             entrySignal U r s false α t g * entrySignal U r s false α (t + l) (g * h)) := by ring
      _ = _ := by rw [hphase]
  simp_rw [hbool, ← Finset.mul_sum]
  congr 1
  have hU_left : (U.ρ g)ᴴ * U.ρ g = 1 := by
    have hAdj : (U.ρ g)ᴴ = U.ρ g⁻¹ := by
      calc (U.ρ g)ᴴ = 1 * (U.ρ g)ᴴ := (Matrix.one_mul _).symm
        _ = (U.ρ g⁻¹ * U.ρ g) * (U.ρ g)ᴴ := by rw [← map_mul, inv_mul_cancel, map_one]
        _ = U.ρ g⁻¹ * (U.ρ g * (U.ρ g)ᴴ) := Matrix.mul_assoc _ _ _
        _ = U.ρ g⁻¹ * 1 := by rw [U.hUnitary g]
        _ = U.ρ g⁻¹ := Matrix.mul_one _
    rw [hAdj, ← map_mul, inv_mul_cancel, map_one]
  have htr : (∑ r : Fin d, ∑ s : Fin d, star (U.ρ g r s) * U.ρ (g * h) r s) =
      Matrix.trace (U.ρ h) := by
    rw [U.ρ.map_mul]
    calc (∑ r : Fin d, ∑ s : Fin d, star (U.ρ g r s) * (U.ρ g * U.ρ h) r s)
        = ∑ s : Fin d, ∑ r : Fin d, (U.ρ g)ᴴ s r * (U.ρ g * U.ρ h) r s := by
          rw [Finset.sum_comm]; rfl
      _ = ∑ s : Fin d, ((U.ρ g)ᴴ * (U.ρ g * U.ρ h)) s s := by
          refine Finset.sum_congr rfl fun s _ => by simp [Matrix.mul_apply]
      _ = ∑ s : Fin d, (U.ρ h) s s := by
          rw [← Matrix.mul_assoc, hU_left, Matrix.one_mul]
      _ = Matrix.trace (U.ρ h) := rfl
  have hre : (∑ r : Fin d, ∑ s : Fin d,
      (star (U.ρ g r s) * U.ρ (g * h) r s *
        Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))).re) =
      ((∑ r : Fin d, ∑ s : Fin d, star (U.ρ g r s) * U.ρ (g * h) r s) *
        Complex.exp (-((α : ℂ) * Complex.I) * (l : ℂ))).re := by
    rw [Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul, Complex.re_sum]
  rw [hre, htr]

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert x s hx ih =>
    have hfun : (fun t => ∑ i ∈ insert x s, f i t) = (fun t => f x t + ∑ i ∈ s, f i t) := by
      funext t; exact Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Bridge B2(a) main theorem: from `IndependentBandProfileData` (using `bandLen < log 2`,
`U.fixedSubspace = ⊥`, bi-invariant `haarH`, entry integrability independent of `X`, and for
`1 ≤ X` the supplied distinct-band expectation factorization `hDistinctBandIndep`, per-band mean
`hMeanDensity`, and Fubini interchange `hExpectOutcomeFubini`), proves for `1 ≤ X` the displayed
summed expected-correlation expansion with literal zero linear contribution for any
`frameBase : ℕ → I.H → I.H`. -/
theorem theorem_2_2_independent_band_expansion_bridge (I : IndependentBandProfileData)
    (frameBase : ℕ → I.H → I.H) :
    ∀ α X : ℝ, 1 ≤ X →
      (∑ r : Fin I.d, ∑ s : Fin I.d, ∑ σ : Bool,
        (I.probSpace α X).expect (I.outcomeR α X r s σ)) =
      (2 * (I.d : ℝ) ^ 2) * I.baseR0 X +
        2 * (I.eta / 2) * (∑ _r : Fin I.d, ∑ _s : Fin I.d, ∑ _σ : Bool, (0 : ℝ)) +
        ∑ r : Fin I.d, ∑ s : Fin I.d, ∑ σ : Bool,
          ∑ p ∈ retainedPrimesLe I.isRetainedPrime ⌊Real.exp X⌋₊,
            ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
              if (j : ℝ) * Real.log (p : ℝ) < X then
                Real.log (p : ℝ) *
                  ∑ h ∈ I.supp p, I.prob p h *
                    ∫ t in (0 : ℝ)..(X - (j : ℝ) * Real.log (p : ℝ)),
                      Real.exp t *
                        deltaPrefixDensity I.U I.bandLen I.eta r s σ α t (frameBase p h) *
                        deltaPrefixDensity I.U I.bandLen I.eta r s σ α
                          (t + (j : ℝ) * Real.log (p : ℝ)) (frameBase p h * h ^ j)
              else 0 := by
  intro α X hX
  have hLinSumZero : (∑ _r : Fin I.d, ∑ _s : Fin I.d, ∑ _σ : Bool, (0 : ℝ)) = 0 := by simp
  rw [hLinSumZero, mul_zero, add_zero]
  -- Helper: integrability & continuity of Haar average of shifted deltaPrefixDensity product
  have hIntDeltaProd : ∀ (r s : Fin I.d) (σ : Bool) (t l : ℝ) (h : I.H),
      I.haarH.isInt (fun g =>
        deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h)) ∧
      Continuous (fun t : ℝ =>
        Real.exp t * I.haarH.haar (fun g =>
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h))) := by
    intro r s σ t₀ l h
    let cA : ℝ → ℝ := fun t =>
      if σ then (Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))).im
      else (Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))).re
    let cB : ℝ → ℝ := fun t =>
      if σ then (Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))).re
      else -(Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))).im
    have hExpDecomp : ∀ (t : ℝ) (g : I.H),
        deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h) =
        ((I.eta / 2) ^ 2 * Real.exp (-t / 2) * Real.exp (-(t + l) / 2)) *
          ((cA t * cA (t + l)) * ((I.U.ρ g r s).re * (I.U.ρ (g * h) r s).re) +
           (cA t * cB (t + l)) * ((I.U.ρ g r s).re * (I.U.ρ (g * h) r s).im) +
           (cB t * cA (t + l)) * ((I.U.ρ g r s).im * (I.U.ρ (g * h) r s).re) +
           (cB t * cB (t + l)) * ((I.U.ρ g r s).im * (I.U.ρ (g * h) r s).im)) := by
      intro t g
      rw [deltaPrefixDensity_eq, deltaPrefixDensity_eq,
        entrySignal_linear_decomp, entrySignal_linear_decomp]
      dsimp only [cA, cB]
      ring
    have hIntAt : ∀ t : ℝ, I.haarH.isInt (fun g =>
        deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h)) := fun t => by
      have hfun : (fun g =>
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h)) =
          (fun g => ((I.eta / 2) ^ 2 * Real.exp (-t / 2) * Real.exp (-(t + l) / 2)) *
            ((cA t * cA (t + l)) * ((I.U.ρ g r s).re * (I.U.ρ (g * h) r s).re) +
             (cA t * cB (t + l)) * ((I.U.ρ g r s).re * (I.U.ρ (g * h) r s).im) +
             (cB t * cA (t + l)) * ((I.U.ρ g r s).im * (I.U.ρ (g * h) r s).re) +
             (cB t * cB (t + l)) * ((I.U.ρ g r s).im * (I.U.ρ (g * h) r s).im))) :=
        funext (hExpDecomp t)
      rw [hfun]
      exact I.haarH.hIntSmul _ _ (I.haarH.hIntAdd _ _
        (I.haarH.hIntAdd _ _
          (I.haarH.hIntAdd _ _
            (I.haarH.hIntSmul _ _ (I.hIntEntryProdReRe r s h))
            (I.haarH.hIntSmul _ _ (I.hIntEntryProdReIm r s h)))
          (I.haarH.hIntSmul _ _ (I.hIntEntryProdImRe r s h)))
        (I.haarH.hIntSmul _ _ (I.hIntEntryProdImIm r s h)))
    refine ⟨hIntAt t₀, ?_⟩
    have hHaarEq : ∀ t : ℝ,
        Real.exp t * I.haarH.haar (fun g =>
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h)) =
        Real.exp t * (((I.eta / 2) ^ 2 * Real.exp (-t / 2) * Real.exp (-(t + l) / 2)) *
          ((cA t * cA (t + l)) * I.haarH.haar (fun g => (I.U.ρ g r s).re * (I.U.ρ (g * h) r s).re) +
           (cA t * cB (t + l)) * I.haarH.haar (fun g => (I.U.ρ g r s).re * (I.U.ρ (g * h) r s).im) +
           (cB t * cA (t + l)) * I.haarH.haar (fun g => (I.U.ρ g r s).im * (I.U.ρ (g * h) r s).re) +
           (cB t * cB (t + l)) * I.haarH.haar (fun g => (I.U.ρ g r s).im * (I.U.ρ (g * h) r s).im))) := by
      intro t
      congr 1
      have hfun := funext (hExpDecomp t)
      rw [hfun]
      have h1 := I.haarH.hIntSmul (cA t * cA (t + l)) _ (I.hIntEntryProdReRe r s h)
      have h2 := I.haarH.hIntSmul (cA t * cB (t + l)) _ (I.hIntEntryProdReIm r s h)
      have h3 := I.haarH.hIntSmul (cB t * cA (t + l)) _ (I.hIntEntryProdImRe r s h)
      have h4 := I.haarH.hIntSmul (cB t * cB (t + l)) _ (I.hIntEntryProdImIm r s h)
      rw [I.haarH.hHaarSmul _ _ (I.haarH.hIntAdd _ _ (I.haarH.hIntAdd _ _ (I.haarH.hIntAdd _ _ h1 h2) h3) h4),
        I.haarH.hHaarAdd _ _ (I.haarH.hIntAdd _ _ (I.haarH.hIntAdd _ _ h1 h2) h3) h4,
        I.haarH.hHaarAdd _ _ (I.haarH.hIntAdd _ _ h1 h2) h3,
        I.haarH.hHaarAdd _ _ h1 h2,
        I.haarH.hHaarSmul _ _ (I.hIntEntryProdReRe r s h),
        I.haarH.hHaarSmul _ _ (I.hIntEntryProdReIm r s h),
        I.haarH.hHaarSmul _ _ (I.hIntEntryProdImRe r s h),
        I.haarH.hHaarSmul _ _ (I.hIntEntryProdImIm r s h)]
    have hfunT : (fun t : ℝ => Real.exp t * I.haarH.haar (fun g =>
        deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h))) =
        (fun t : ℝ => Real.exp t * (((I.eta / 2) ^ 2 * Real.exp (-t / 2) * Real.exp (-(t + l) / 2)) *
          ((cA t * cA (t + l)) * I.haarH.haar (fun g => (I.U.ρ g r s).re * (I.U.ρ (g * h) r s).re) +
           (cA t * cB (t + l)) * I.haarH.haar (fun g => (I.U.ρ g r s).re * (I.U.ρ (g * h) r s).im) +
           (cB t * cA (t + l)) * I.haarH.haar (fun g => (I.U.ρ g r s).im * (I.U.ρ (g * h) r s).re) +
           (cB t * cB (t + l)) * I.haarH.haar (fun g => (I.U.ρ g r s).im * (I.U.ρ (g * h) r s).im)))) :=
      funext hHaarEq
    rw [hfunT]
    have hExpC : Continuous (fun t : ℝ => Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hcA : Continuous cA := by
      cases σ
      · exact Complex.continuous_re.comp hExpC
      · exact Complex.continuous_im.comp hExpC
    have hcB : Continuous cB := by
      cases σ
      · exact (Complex.continuous_im.comp hExpC).neg
      · exact Complex.continuous_re.comp hExpC
    fun_prop
  -- Step 1: For each (r, s, σ), split E[outcomeR] = baseR0 X + Haar-averaged quadratic term
  have hPerEntry : ∀ (r s : Fin I.d) (σ : Bool),
      (I.probSpace α X).expect (I.outcomeR α X r s σ) =
      I.baseR0 X +
        ∑ p ∈ retainedPrimesLe I.isRetainedPrime ⌊Real.exp X⌋₊,
          ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
            if (j : ℝ) * Real.log (p : ℝ) < X then
              Real.log (p : ℝ) *
                ∑ h ∈ I.supp p, I.prob p h *
                  ∫ t in (0 : ℝ)..(X - (j : ℝ) * Real.log (p : ℝ)),
                    Real.exp t *
                      I.haarH.haar (fun g =>
                        deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
                          deltaPrefixDensity I.U I.bandLen I.eta r s σ α
                            (t + (j : ℝ) * Real.log (p : ℝ)) (g * h ^ j))
            else 0 := by
    intro r s σ
    rw [I.hExpectOutcomeFubini α X r s σ hX]
    unfold IndependentBandProfileData.baseR0
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hpMem => ?_
    have hpPrime : Nat.Prime p := ((Finset.mem_filter.mp hpMem).2).1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hjMem => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjMem).1
    set l : ℝ := (j : ℝ) * Real.log (p : ℝ)
    by_cases hl : l < X
    · simp only [hl, ↓reduceIte]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← mul_add]
      congr 1
      have h0le : 0 ≤ X - l := by linarith
      have hIntBase : IntervalIntegrable
          (fun t : ℝ => Real.exp t *
            prefixRetainedDensity (bandStart I.bandLen t) I.eta 0 t *
            prefixRetainedDensity (bandStart I.bandLen (t + l)) I.eta 0 (t + l))
          volume 0 (X - l) := by
        have hfun : (fun t : ℝ => Real.exp t *
            prefixRetainedDensity (bandStart I.bandLen t) I.eta 0 t *
            prefixRetainedDensity (bandStart I.bandLen (t + l)) I.eta 0 (t + l)) =
            (fun _ : ℝ => Real.exp (-l / 2)) := by
          funext t
          rw [prefixRetainedDensity_zero_eq, prefixRetainedDensity_zero_eq,
            ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        rw [hfun]
        exact intervalIntegrable_const
      have hIntQuad : IntervalIntegrable
          (fun t : ℝ => Real.exp t * I.haarH.haar (fun g =>
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
              deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j)))
          volume 0 (X - l) :=
        (hIntDeltaProd r s σ 0 l (h ^ j)).2.intervalIntegrable 0 (X - l)
      rw [← intervalIntegral.integral_add hIntBase hIntQuad]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le h0le] at ht
      have ht0 : 0 ≤ t := ht.1
      have hl0 : 0 ≤ l := by
        have hp2 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpPrime.one_lt.le
        exact mul_nonneg (Nat.cast_nonneg j) (Real.log_nonneg hp2)
      have htl0 : 0 ≤ t + l := add_nonneg ht0 hl0
      have hDisjBand : ⌊t / I.bandLen⌋₊ ≠ ⌊(t + l) / I.bandLen⌋₊ :=
        band_disjoint_of_lag I.hBandLenPos I.hBandLenLtLog2 hpPrime hj1 ht0
      have hPoint : ∀ g : I.H,
          (I.probSpace α X).expect (fun ω =>
            I.randDensity α X r s σ ω t g *
              I.randDensity α X r s σ ω (t + l) (g * h ^ j)) =
          prefixRetainedDensity (bandStart I.bandLen t) I.eta 0 t *
            prefixRetainedDensity (bandStart I.bandLen (t + l)) I.eta 0 (t + l) +
          prefixRetainedDensity (bandStart I.bandLen t) I.eta 0 t *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j) +
          prefixRetainedDensity (bandStart I.bandLen (t + l)) I.eta 0 (t + l) *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g +
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j) := by
        intro g
        have htX : t ≤ X := by linarith [ht.2, hl0]
        have htlX : t + l ≤ X := by linarith [ht.2]
        rw [I.hDistinctBandIndep α X r s σ t (t + l) g (g * h ^ j) hX ht0 htX htl0 htlX hDisjBand,
          I.hMeanDensity α X r s σ t g hX ht0 htX,
          I.hMeanDensity α X r s σ (t + l) (g * h ^ j) hX htl0 htlX]
        unfold deltaPrefixDensity
        ring
      have hfunG := funext hPoint
      rw [hfunG]
      -- Compute Haar expectation of the 4 terms
      have hEnt1 := haar_entrySignal_eq_zero I.U I.hNoInv I.haarH I.hIntEntryRe I.hIntEntryIm r s σ α t
      have hEnt2 := haar_entrySignal_eq_zero I.U I.hNoInv I.haarH I.hIntEntryRe I.hIntEntryIm r s σ α (t + l)
      have hDel1 : I.haarH.isInt (fun g => deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g) ∧
          I.haarH.haar (fun g => deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g) = 0 := by
        have hEq : (fun g => deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g) =
            (fun g => ((I.eta / 2) * Real.exp (-t / 2)) * entrySignal I.U r s σ α t g) := by
          funext g; exact deltaPrefixDensity_eq I.U I.bandLen I.eta r s σ α t g
        rw [hEq]
        refine ⟨I.haarH.hIntSmul _ _ hEnt1.1, ?_⟩
        rw [I.haarH.hHaarSmul _ _ hEnt1.1, hEnt1.2, mul_zero]
      have hDel2 : I.haarH.isInt (fun g => deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j)) ∧
          I.haarH.haar (fun g => deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j)) = 0 := by
        have hDel2Base : I.haarH.isInt (fun g => deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) g) ∧
            I.haarH.haar (fun g => deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) g) = 0 := by
          have hEq : (fun g => deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) g) =
              (fun g => ((I.eta / 2) * Real.exp (-(t + l) / 2)) * entrySignal I.U r s σ α (t + l) g) := by
            funext g; exact deltaPrefixDensity_eq I.U I.bandLen I.eta r s σ α (t + l) g
          rw [hEq]
          refine ⟨I.haarH.hIntSmul _ _ hEnt2.1, ?_⟩
          rw [I.haarH.hHaarSmul _ _ hEnt2.1, hEnt2.2, mul_zero]
        have hR := I.haarH.hRightInv (h ^ j) _ hDel2Base.1
        exact ⟨hR.1, hR.2.trans hDel2Base.2⟩
      have hI0 := I.haarH.hIntConst (prefixRetainedDensity (bandStart I.bandLen t) I.eta 0 t *
        prefixRetainedDensity (bandStart I.bandLen (t + l)) I.eta 0 (t + l))
      have hI1 := I.haarH.hIntSmul (prefixRetainedDensity (bandStart I.bandLen t) I.eta 0 t) _ hDel2.1
      have hI2 := I.haarH.hIntSmul (prefixRetainedDensity (bandStart I.bandLen (t + l)) I.eta 0 (t + l)) _ hDel1.1
      have hI3 := (hIntDeltaProd r s σ t l (h ^ j)).1
      rw [I.haarH.hHaarAdd _ _ (I.haarH.hIntAdd _ _ (I.haarH.hIntAdd _ _ hI0 hI1) hI2) hI3,
        I.haarH.hHaarAdd _ _ (I.haarH.hIntAdd _ _ hI0 hI1) hI2,
        I.haarH.hHaarAdd _ _ hI0 hI1,
        I.haarH.hHaarConst,
        I.haarH.hHaarSmul _ _ hDel2.1, hDel2.2, mul_zero,
        I.haarH.hHaarSmul _ _ hDel1.1, hDel1.2, mul_zero]
      ring
    · simp [hl]
  -- Step 2: Sum over all 2 d^2 triples (r, s, σ) and apply unitary frame invariance
  simp_rw [hPerEntry, Finset.sum_add_distrib]
  have hBaseSum : (∑ _r : Fin I.d, ∑ _s : Fin I.d, ∑ _σ : Bool, I.baseR0 X) =
      (2 * (I.d : ℝ) ^ 2) * I.baseR0 X := by
    simp only [Finset.sum_const, Fintype.card_bool, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hBaseSum]
  congr 1
  -- Pull the (r, s, σ) sum inside (p, j, h, ∫ t, haarH), replace g with frameBase p h, and push back out
  let QHaar : Fin I.d → Fin I.d → Bool → ℕ → ℕ → I.H → ℝ → ℝ := fun r s σ p j h t =>
    Real.exp t * I.haarH.haar (fun g =>
      deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
        deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + (j : ℝ) * Real.log (p : ℝ)) (g * h ^ j))
  let QFrame : Fin I.d → Fin I.d → Bool → ℕ → ℕ → I.H → ℝ → ℝ := fun r s σ p j h t =>
    Real.exp t *
      deltaPrefixDensity I.U I.bandLen I.eta r s σ α t (frameBase p h) *
      deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + (j : ℝ) * Real.log (p : ℝ))
        (frameBase p h * h ^ j)
  -- Helper to swap triple sum (r, s, σ) past (p, j, h)
  have hSwap : ∀ (F : Fin I.d → Fin I.d → Bool → ℕ → ℕ → I.H → ℝ),
      (∑ r : Fin I.d, ∑ s : Fin I.d, ∑ σ : Bool,
        ∑ p ∈ retainedPrimesLe I.isRetainedPrime ⌊Real.exp X⌋₊,
          ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
            if (j : ℝ) * Real.log (p : ℝ) < X then
              Real.log (p : ℝ) * ∑ h ∈ I.supp p, I.prob p h * F r s σ p j h
            else 0) =
      ∑ p ∈ retainedPrimesLe I.isRetainedPrime ⌊Real.exp X⌋₊,
        ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
          if (j : ℝ) * Real.log (p : ℝ) < X then
            Real.log (p : ℝ) *
              ∑ h ∈ I.supp p, I.prob p h *
                (∑ r : Fin I.d, ∑ s : Fin I.d, ∑ σ : Bool, F r s σ p j h)
          else 0 := by
    intro F
    have h1 : ∀ (r s : Fin I.d),
        (∑ σ : Bool, ∑ p ∈ retainedPrimesLe I.isRetainedPrime ⌊Real.exp X⌋₊,
          ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
            if (j : ℝ) * Real.log (p : ℝ) < X then
              Real.log (p : ℝ) * ∑ h ∈ I.supp p, I.prob p h * F r s σ p j h
            else 0) =
        ∑ p ∈ retainedPrimesLe I.isRetainedPrime ⌊Real.exp X⌋₊,
          ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
            if (j : ℝ) * Real.log (p : ℝ) < X then
              Real.log (p : ℝ) * ∑ h ∈ I.supp p, I.prob p h * (∑ σ : Bool, F r s σ p j h)
            else 0 := fun r s => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
      · simp
    simp_rw [h1]
    have h2 : ∀ (r : Fin I.d),
        (∑ s : Fin I.d, ∑ p ∈ retainedPrimesLe I.isRetainedPrime ⌊Real.exp X⌋₊,
          ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
            if (j : ℝ) * Real.log (p : ℝ) < X then
              Real.log (p : ℝ) * ∑ h ∈ I.supp p, I.prob p h * (∑ σ : Bool, F r s σ p j h)
            else 0) =
        ∑ p ∈ retainedPrimesLe I.isRetainedPrime ⌊Real.exp X⌋₊,
          ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
            if (j : ℝ) * Real.log (p : ℝ) < X then
              Real.log (p : ℝ) * ∑ h ∈ I.supp p, I.prob p h *
                (∑ s : Fin I.d, ∑ σ : Bool, F r s σ p j h)
            else 0 := fun r => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
      · simp
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
    · simp
  rw [hSwap (fun r s σ p j h => ∫ t in (0 : ℝ)..(X - (j : ℝ) * Real.log (p : ℝ)), QHaar r s σ p j h t),
      hSwap (fun r s σ p j h => ∫ t in (0 : ℝ)..(X - (j : ℝ) * Real.log (p : ℝ)), QFrame r s σ p j h t)]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
  set l : ℝ := (j : ℝ) * Real.log (p : ℝ)
  split_ifs with hl
  · congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1
    -- Pull triple sum inside ∫ t in 0..(X - l) on both sides
    have hIntH : ∀ r s σ, IntervalIntegrable (QHaar r s σ p j h) volume 0 (X - l) :=
      fun r s σ => (hIntDeltaProd r s σ 0 l (h ^ j)).2.intervalIntegrable 0 (X - l)
    have hIntF : ∀ r s σ, IntervalIntegrable (QFrame r s σ p j h) volume 0 (X - l) := by
      intro r s σ
      refine Continuous.intervalIntegrable ?_ 0 (X - l)
      have hEq : QFrame r s σ p j h = fun t =>
          Real.exp t *
            ((I.eta / 2) * Real.exp (-t / 2) * entrySignal I.U r s σ α t (frameBase p h)) *
            ((I.eta / 2) * Real.exp (-(t + l) / 2) *
              entrySignal I.U r s σ α (t + l) (frameBase p h * h ^ j)) := by
        funext t
        dsimp only [QFrame]
        rw [deltaPrefixDensity_eq, deltaPrefixDensity_eq]
      rw [hEq]
      have hExpC : Continuous (fun t : ℝ => Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hSigC : ∀ (g : I.H) (shift : ℝ),
          Continuous (fun t : ℝ => entrySignal I.U r s σ α (t + shift) g) := fun g shift => by
        have hS : (fun t : ℝ => entrySignal I.U r s σ α (t + shift) g) =
            (fun t : ℝ =>
              let z : ℂ := Complex.exp (-((α : ℂ) * Complex.I) * ((t + shift : ℝ) : ℂ)) * I.U.ρ g r s
              if σ then z.im else z.re) := rfl
        rw [hS]
        have hzc : Continuous (fun t : ℝ =>
            Complex.exp (-((α : ℂ) * Complex.I) * ((t + shift : ℝ) : ℂ)) * I.U.ρ g r s) :=
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.add continuous_const)))).mul continuous_const
        cases σ
        · exact Complex.continuous_re.comp hzc
        · exact Complex.continuous_im.comp hzc
      have hS0 : Continuous (fun t : ℝ => entrySignal I.U r s σ α t (frameBase p h)) := by
        simpa using hSigC (frameBase p h) 0
      have hSl := hSigC (frameBase p h * h ^ j) l
      fun_prop
    have hSumInt : ∀ (G : Fin I.d → Fin I.d → Bool → ℝ → ℝ),
        (∀ r s σ, IntervalIntegrable (G r s σ) volume 0 (X - l)) →
        (∑ r : Fin I.d, ∑ s : Fin I.d, ∑ σ : Bool, ∫ t in (0 : ℝ)..(X - l), G r s σ t) =
        ∫ t in (0 : ℝ)..(X - l), (∑ r : Fin I.d, ∑ s : Fin I.d, ∑ σ : Bool, G r s σ t) := by
      intro G hG
      have h1 : ∀ r s, (∑ σ : Bool, ∫ t in (0 : ℝ)..(X - l), G r s σ t) =
          ∫ t in (0 : ℝ)..(X - l), ∑ σ : Bool, G r s σ t := fun r s =>
        (intervalIntegral.integral_finsetSum fun σ _ => hG r s σ).symm
      have hIntS : ∀ r s, IntervalIntegrable (fun t => ∑ σ : Bool, G r s σ t) volume 0 (X - l) :=
        fun r s => intervalIntegrable_finset_sum_fun Finset.univ (fun σ => G r s σ) 0 (X - l)
          (fun σ _ => hG r s σ)
      have h2 : ∀ r, (∑ s : Fin I.d, ∫ t in (0 : ℝ)..(X - l), ∑ σ : Bool, G r s σ t) =
          ∫ t in (0 : ℝ)..(X - l), ∑ s : Fin I.d, ∑ σ : Bool, G r s σ t := fun r =>
        (intervalIntegral.integral_finsetSum fun s _ => hIntS r s).symm
      have hIntR : ∀ r, IntervalIntegrable (fun t => ∑ s : Fin I.d, ∑ σ : Bool, G r s σ t) volume 0 (X - l) :=
        fun r => intervalIntegrable_finset_sum_fun Finset.univ (fun s t => ∑ σ : Bool, G r s σ t) 0 (X - l)
          (fun s _ => hIntS r s)
      calc (∑ r : Fin I.d, ∑ s : Fin I.d, ∑ σ : Bool, ∫ t in (0 : ℝ)..(X - l), G r s σ t)
          = ∑ r : Fin I.d, ∑ s : Fin I.d, ∫ t in (0 : ℝ)..(X - l), ∑ σ : Bool, G r s σ t :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => h1 r s
        _ = ∑ r : Fin I.d, ∫ t in (0 : ℝ)..(X - l), ∑ s : Fin I.d, ∑ σ : Bool, G r s σ t :=
            Finset.sum_congr rfl fun r _ => h2 r
        _ = ∫ t in (0 : ℝ)..(X - l), ∑ r : Fin I.d, ∑ s : Fin I.d, ∑ σ : Bool, G r s σ t :=
            (intervalIntegral.integral_finsetSum fun r _ => hIntR r).symm
    rw [hSumInt (fun r s σ => QHaar r s σ p j h) hIntH,
        hSumInt (fun r s σ => QFrame r s σ p j h) hIntF]
    refine intervalIntegral.integral_congr fun t _ => ?_
    -- Pointwise equality at each t: Haar average of the 2 d^2 sum equals the constant frame sum!
    dsimp only [QHaar, QFrame]
    simp_rw [← Finset.mul_sum]
    have hHaarInner : ∀ (r s : Fin I.d),
        I.haarH.isInt (fun g => ∑ σ : Bool,
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j)) ∧
        (∑ σ : Bool, I.haarH.haar (fun g =>
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j))) =
        I.haarH.haar (fun g => ∑ σ : Bool,
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j)) := fun r s =>
      let res := haar_sum I.haarH Finset.univ
        (fun σ g => deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j))
        (fun σ _ => (hIntDeltaProd r s σ t l (h ^ j)).1)
      ⟨res.1, res.2.symm⟩
    have hHaarMid : ∀ r : Fin I.d,
        I.haarH.isInt (fun g => ∑ s : Fin I.d, ∑ σ : Bool,
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j)) ∧
        (∑ s : Fin I.d, ∑ σ : Bool, I.haarH.haar (fun g =>
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j))) =
        I.haarH.haar (fun g => ∑ s : Fin I.d, ∑ σ : Bool,
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j)) := fun r => by
      have hInnerEq :
          (∑ s : Fin I.d, ∑ σ : Bool, I.haarH.haar (fun g =>
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
              deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j))) =
          ∑ s : Fin I.d, I.haarH.haar (fun g => ∑ σ : Bool,
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
              deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j)) :=
        Finset.sum_congr rfl fun s _ => (hHaarInner r s).2
      let res := haar_sum I.haarH Finset.univ
        (fun s g => ∑ σ : Bool,
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j))
        (fun s _ => (hHaarInner r s).1)
      exact ⟨res.1, hInnerEq.trans res.2.symm⟩
    have hMidEq :
        (∑ r : Fin I.d, ∑ s : Fin I.d, ∑ σ : Bool, I.haarH.haar (fun g =>
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j))) =
        ∑ r : Fin I.d, I.haarH.haar (fun g => ∑ s : Fin I.d, ∑ σ : Bool,
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j)) :=
      Finset.sum_congr rfl fun r _ => (hHaarMid r).2
    rw [hMidEq]
    rw [← (haar_sum I.haarH Finset.univ
      (fun r g => ∑ s : Fin I.d, ∑ σ : Bool,
        deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j))
      (fun r _ => (hHaarMid r).1)).2]
    have hConstG :
        (fun g : I.H => ∑ r : Fin I.d, ∑ s : Fin I.d, ∑ σ : Bool,
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α t g *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (g * h ^ j)) =
        (fun _ : I.H => ∑ r : Fin I.d, ∑ s : Fin I.d, ∑ σ : Bool,
          deltaPrefixDensity I.U I.bandLen I.eta r s σ α t (frameBase p h) *
            deltaPrefixDensity I.U I.bandLen I.eta r s σ α (t + l) (frameBase p h * h ^ j)) := by
      funext g
      rw [sum_quad_delta_eq_trace I.U I.bandLen I.eta α t l g (h ^ j),
          sum_quad_delta_eq_trace I.U I.bandLen I.eta α t l (frameBase p h) (h ^ j)]
    rw [hConstG, I.haarH.hHaarConst]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun σ _ => by dsimp only [l]; ring
  · rfl

/-! ============================================================================
    BRIDGE B2(b): Actual Induced Unitary Rep & FieldPrimeContext.hInducedOrbit
    ============================================================================ -/

private lemma coset_mem_iff_eq_smul {H : Type*} [Group H] (H_D : Subgroup H)
    (g : H) (q₁ q₂ : H ⧸ H_D) :
    (Quotient.out q₁)⁻¹ * g * Quotient.out q₂ ∈ H_D ↔ g • q₂ = q₁ := by
  have h1 : (QuotientGroup.mk (Quotient.out q₁) : H ⧸ H_D) = q₁ := QuotientGroup.out_eq' q₁
  have h2 : (QuotientGroup.mk (Quotient.out q₂) : H ⧸ H_D) = q₂ := QuotientGroup.out_eq' q₂
  constructor
  · intro hmem
    have heq := QuotientGroup.eq.mpr (by simpa [mul_assoc] using hmem)
    change (QuotientGroup.mk (Quotient.out q₁) : H ⧸ H_D) =
      g • (QuotientGroup.mk (Quotient.out q₂) : H ⧸ H_D) at heq
    rw [h1, h2] at heq
    exact heq.symm
  · intro hsmul
    have hmk : (QuotientGroup.mk (Quotient.out q₁) : H ⧸ H_D) =
        QuotientGroup.mk (g * Quotient.out q₂) := by
      have hact : (QuotientGroup.mk (g * Quotient.out q₂) : H ⧸ H_D) =
          g • (QuotientGroup.mk (Quotient.out q₂) : H ⧸ H_D) := rfl
      rw [hact, h1, h2, hsmul]
    have hmem := QuotientGroup.eq.mp hmk
    simpa [mul_assoc] using hmem

/-- Explicit construction of the finite-index induced unitary representation `Ind_{H_D}^H W`
as a `UnitaryMatrixRep H (k * d)`, together with Frobenius reciprocity
(`W.fixedSubspace = ⊥ → (Ind W).fixedSubspace = ⊥`) and exact Frobenius trace identity
`tr((Ind W)(h ^ m)) = inducedFrobTrace H_D W h m`. -/
noncomputable def inducedUnitaryRep {H : Type*} [Group H]
    (H_D : Subgroup H) [DecidablePred (· ∈ H_D)] {k d : ℕ}
    (e : Fin k ≃ (H ⧸ H_D)) (W : UnitaryMatrixRep H_D d) :
    UnitaryMatrixRep H (k * d) where
  ρ :=
    { toFun := inducedBlockMatrix H_D e W
      map_one' := by
        ext a b
        dsimp only [inducedBlockMatrix]
        set pa := finProdFinEquiv.symm a
        set pb := finProdFinEquiv.symm b
        have hmem_iff : (Quotient.out (e pa.1))⁻¹ * 1 * Quotient.out (e pb.1) ∈ H_D ↔ pa.1 = pb.1 := by
          rw [coset_mem_iff_eq_smul, one_smul]
          exact ⟨fun h => e.injective h.symm, fun h => by rw [h]⟩
        by_cases hi : pa.1 = pb.1
        · have hmem : (Quotient.out (e pa.1))⁻¹ * 1 * Quotient.out (e pb.1) ∈ H_D :=
            hmem_iff.mpr hi
          simp only [hmem, ↓reduceDIte]
          have hsub : (⟨(Quotient.out (e pa.1))⁻¹ * 1 * Quotient.out (e pb.1), hmem⟩ : H_D) = 1 := by
            ext; simp [hi]
          rw [hsub, W.ρ.map_one, Matrix.one_apply, Matrix.one_apply]
          have hab : a = b ↔ pa.2 = pb.2 := by
            constructor
            · intro h; simp [pa, pb, h]
            · intro hr
              have hp : pa = pb := Prod.ext hi hr
              exact finProdFinEquiv.symm.injective hp
          simp [hab]
        · have hnmem : ¬ (Quotient.out (e pa.1))⁻¹ * 1 * Quotient.out (e pb.1) ∈ H_D :=
            fun h => hi (hmem_iff.mp h)
          have hab : a ≠ b := fun h => hi (by simp [pa, pb, h])
          simp only [hnmem, ↓reduceDIte, Matrix.one_apply, hab, ↓reduceIte]
      map_mul' := fun g₁ g₂ => by
        ext a b
        rw [Matrix.mul_apply]
        rw [← Equiv.sum_comp finProdFinEquiv]
        simp only [inducedBlockMatrix, Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type]
        set ia := (finProdFinEquiv.symm a).1
        set ra := (finProdFinEquiv.symm a).2
        set ib := (finProdFinEquiv.symm b).1
        set rb := (finProdFinEquiv.symm b).2
        let im : Fin k := e.symm (g₂ • e ib)
        have him : e im = g₂ • e ib := e.apply_symm_apply _
        have hsingle : ∀ j : Fin k, j ≠ im →
            (∑ r : Fin d,
              (if h₁ : (Quotient.out (e ia))⁻¹ * g₁ * Quotient.out (e j) ∈ H_D then
                W.ρ ⟨(Quotient.out (e ia))⁻¹ * g₁ * Quotient.out (e j), h₁⟩ ra r else 0) *
              (if h₂ : (Quotient.out (e j))⁻¹ * g₂ * Quotient.out (e ib) ∈ H_D then
                W.ρ ⟨(Quotient.out (e j))⁻¹ * g₂ * Quotient.out (e ib), h₂⟩ r rb else 0)) = 0 := by
          intro j hj
          have hn2 : ¬ (Quotient.out (e j))⁻¹ * g₂ * Quotient.out (e ib) ∈ H_D := by
            rw [coset_mem_iff_eq_smul]
            intro heq
            exact hj (e.injective (heq.symm.trans him.symm))
          simp [hn2]
        rw [Finset.sum_eq_single im (fun j _ hj => hsingle j hj) (fun h => (h (Finset.mem_univ _)).elim)]
        have h2 : (Quotient.out (e im))⁻¹ * g₂ * Quotient.out (e ib) ∈ H_D :=
          (coset_mem_iff_eq_smul H_D g₂ (e im) (e ib)).mpr him.symm
        have h1_iff : (Quotient.out (e ia))⁻¹ * g₁ * Quotient.out (e im) ∈ H_D ↔
            (Quotient.out (e ia))⁻¹ * (g₁ * g₂) * Quotient.out (e ib) ∈ H_D := by
          rw [coset_mem_iff_eq_smul, coset_mem_iff_eq_smul, him, mul_smul]
        by_cases h12 : (Quotient.out (e ia))⁻¹ * (g₁ * g₂) * Quotient.out (e ib) ∈ H_D
        · have h1 : (Quotient.out (e ia))⁻¹ * g₁ * Quotient.out (e im) ∈ H_D := h1_iff.mpr h12
          simp only [h12, h1, h2, ↓reduceDIte]
          have hprod :
              (⟨(Quotient.out (e ia))⁻¹ * g₁ * Quotient.out (e im), h1⟩ : H_D) *
              (⟨(Quotient.out (e im))⁻¹ * g₂ * Quotient.out (e ib), h2⟩ : H_D) =
              ⟨(Quotient.out (e ia))⁻¹ * (g₁ * g₂) * Quotient.out (e ib), h12⟩ := by
            apply Subtype.ext
            change ((Quotient.out (e ia))⁻¹ * g₁ * Quotient.out (e im)) *
              ((Quotient.out (e im))⁻¹ * g₂ * Quotient.out (e ib)) =
              (Quotient.out (e ia))⁻¹ * (g₁ * g₂) * Quotient.out (e ib)
            group
          rw [← Matrix.mul_apply, ← W.ρ.map_mul, hprod]
        · have hn1 : ¬ (Quotient.out (e ia))⁻¹ * g₁ * Quotient.out (e im) ∈ H_D :=
            fun h => h12 (h1_iff.mp h)
          simp [h12, hn1] }
  hUnitary := fun g => by
    ext a b
    rw [Matrix.mul_apply]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Matrix.conjTranspose_apply, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Fintype.sum_prod_type]
    simp only [inducedBlockMatrix, Equiv.symm_apply_apply]
    set ia := (finProdFinEquiv.symm a).1
    set ra := (finProdFinEquiv.symm a).2
    set ib := (finProdFinEquiv.symm b).1
    set rb := (finProdFinEquiv.symm b).2
    let jm : Fin k := e.symm (g⁻¹ • e ia)
    have hjm : e jm = g⁻¹ • e ia := e.apply_symm_apply _
    have hsingle : ∀ j : Fin k, j ≠ jm →
        (∑ r : Fin d,
          (if h₁ : (Quotient.out (e ia))⁻¹ * g * Quotient.out (e j) ∈ H_D then
            W.ρ ⟨(Quotient.out (e ia))⁻¹ * g * Quotient.out (e j), h₁⟩ ra r else 0) *
          star (if h₂ : (Quotient.out (e ib))⁻¹ * g * Quotient.out (e j) ∈ H_D then
            W.ρ ⟨(Quotient.out (e ib))⁻¹ * g * Quotient.out (e j), h₂⟩ rb r else 0)) = 0 := by
      intro j hj
      have hn1 : ¬ (Quotient.out (e ia))⁻¹ * g * Quotient.out (e j) ∈ H_D := by
        rw [coset_mem_iff_eq_smul]
        intro heq
        have h2 : e j = g⁻¹ • e ia := by rw [← heq, inv_smul_smul]
        exact hj (e.injective (h2.trans hjm.symm))
      simp [hn1]
    rw [Finset.sum_eq_single jm (fun j _ hj => hsingle j hj) (fun h => (h (Finset.mem_univ _)).elim)]
    have h1 : (Quotient.out (e ia))⁻¹ * g * Quotient.out (e jm) ∈ H_D := by
      rw [coset_mem_iff_eq_smul, hjm, smul_inv_smul]
    by_cases hi : ia = ib
    · have h2 : (Quotient.out (e ib))⁻¹ * g * Quotient.out (e jm) ∈ H_D := by rwa [← hi]
      simp only [h1, h2, ↓reduceDIte]
      have heqEl :
          (⟨(Quotient.out (e ib))⁻¹ * g * Quotient.out (e jm), h2⟩ : H_D) =
          ⟨(Quotient.out (e ia))⁻¹ * g * Quotient.out (e jm), h1⟩ := by
        ext; simp [hi]
      rw [heqEl]
      have hU := congrFun (congrFun (W.hUnitary ⟨(Quotient.out (e ia))⁻¹ * g * Quotient.out (e jm), h1⟩) ra) rb
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hU
      rw [hU, Matrix.one_apply]
      have hab : a = b ↔ ra = rb := by
        constructor
        · intro h; simp [ra, rb, h]
        · intro hr
          have hp : finProdFinEquiv.symm a = finProdFinEquiv.symm b := Prod.ext hi hr
          exact finProdFinEquiv.symm.injective hp
      simp [hab]
    · have hn2 : ¬ (Quotient.out (e ib))⁻¹ * g * Quotient.out (e jm) ∈ H_D := by
        rw [coset_mem_iff_eq_smul, hjm, smul_inv_smul]
        intro heq; exact hi (e.injective heq)
      have hab : a ≠ b := fun h => hi (by simp [ia, ib, h])
      simp [hn2, hab]

theorem corollary_2_3_induced_unitary_rep {H : Type*} [Group H]
    (H_D : Subgroup H) [Finite (H ⧸ H_D)] [DecidablePred (· ∈ H_D)] {k d : ℕ}
    (e : Fin k ≃ (H ⧸ H_D)) (W : UnitaryMatrixRep H_D d) :
    (W.fixedSubspace = ⊥ → (inducedUnitaryRep H_D e W).fixedSubspace = ⊥) ∧
    (∀ (h : H) (m : ℕ),
      Matrix.trace ((inducedUnitaryRep H_D e W).ρ (h ^ m)) = inducedFrobTrace H_D W h m) := by
  refine ⟨?_, ?_⟩
  · intro hNoInv
    rw [Submodule.eq_bot_iff]
    intro v hv
    funext a
    set ia := (finProdFinEquiv.symm a).1
    set ra := (finProdFinEquiv.symm a).2
    let slice : Fin d → ℂ := fun r => v (finProdFinEquiv (ia, r))
    have hSliceFix : slice ∈ W.fixedSubspace := by
      intro s
      funext r
      let g : H := Quotient.out (e ia) * s.1 * (Quotient.out (e ia))⁻¹
      have hv_g := congrFun (hv g) (finProdFinEquiv (ia, r))
      simp only [Matrix.mulVec, dotProduct] at hv_g
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type] at hv_g
      simp only [inducedUnitaryRep, MonoidHom.coe_mk, OneHom.coe_mk, inducedBlockMatrix,
        Equiv.symm_apply_apply] at hv_g
      have hsingle : ∀ j : Fin k, j ≠ ia →
          (∑ r' : Fin d,
            (if hmem : (Quotient.out (e ia))⁻¹ * g * Quotient.out (e j) ∈ H_D then
              W.ρ ⟨(Quotient.out (e ia))⁻¹ * g * Quotient.out (e j), hmem⟩ r r' else 0) *
            v (finProdFinEquiv (j, r'))) = 0 := by
        intro j hj
        have hnmem : ¬ (Quotient.out (e ia))⁻¹ * g * Quotient.out (e j) ∈ H_D := by
          intro hmem
          have h1 : (Quotient.out (e ia))⁻¹ * g * Quotient.out (e j) =
              s.1 * ((Quotient.out (e ia))⁻¹ * Quotient.out (e j)) := by
            dsimp only [g]; group
          rw [h1] at hmem
          have h2 : (Quotient.out (e ia))⁻¹ * Quotient.out (e j) ∈ H_D := by
            have := H_D.mul_mem (H_D.inv_mem s.2) hmem
            simpa [mul_assoc] using this
          have hq := QuotientGroup.eq.mpr h2
          rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hq
          exact hj (e.injective hq.symm)
        simp [hnmem]
      rw [Finset.sum_eq_single ia (fun j _ hj => hsingle j hj)
        (fun h => (h (Finset.mem_univ _)).elim)] at hv_g
      have hmem : (Quotient.out (e ia))⁻¹ * g * Quotient.out (e ia) ∈ H_D := by
        have hEq : (Quotient.out (e ia))⁻¹ * g * Quotient.out (e ia) = s.1 := by
          dsimp only [g]; group
        rw [hEq]; exact s.2
      have hEl : (⟨(Quotient.out (e ia))⁻¹ * g * Quotient.out (e ia), hmem⟩ : H_D) = s := by
        ext; dsimp only [g]; group
      simp only [hmem, ↓reduceDIte, hEl] at hv_g
      exact hv_g
    rw [hNoInv, Submodule.mem_bot] at hSliceFix
    have h0 := congrFun hSliceFix ra
    have ha_eq : finProdFinEquiv (ia, ra) = a := finProdFinEquiv.apply_symm_apply a
    simpa [slice, ha_eq] using h0
  · intro h m
    classical
    unfold Matrix.trace Matrix.diag inducedFrobTrace
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [inducedUnitaryRep, MonoidHom.coe_mk, OneHom.coe_mk, inducedBlockMatrix,
      Equiv.symm_apply_apply]
    let : Fintype (H ⧸ H_D) := Fintype.ofFinite _
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hFix : (Quotient.out (e i))⁻¹ * h ^ m * Quotient.out (e i) ∈ H_D
    · simp [hFix, Matrix.trace, Matrix.diag]
    · simp [hFix]

/-- Bridge B2(b) main theorem: instantiates `inducedUnitaryRep` and
`corollary_2_3_induced_orbit_trace_application` to derive `(Ind W).fixedSubspace = ⊥` using
`D.hWNoInv : D.W.fixedSubspace = ⊥` and to prove the
weighted numerical orbit equation from the supplied finite support `supp` and real weights `prob`
(probability-law nonnegativity/mass-one conditions are external). -/
theorem corollary_2_3_hInducedOrbit_bridge (D : InducedFieldOrbitBridgeData) :
    (inducedUnitaryRep D.H_D D.cosetEquiv D.W).fixedSubspace = ⊥ ∧
    ∀ p : ℕ, Nat.Prime p → D.isRetainedPrime p → ∀ m : ℕ, 1 ≤ m →
      (∑ h ∈ D.supp p, (D.prob p h : ℂ) *
        Matrix.trace ((inducedUnitaryRep D.H_D D.cosetEquiv D.W).ρ (h ^ m))) =
      ∑ v ∈ D.placesAbove p,
        if D.resDeg v ∣ m then (D.resDeg v : ℂ) * D.bD v (m / D.resDeg v) else 0 := by
  have hInd := corollary_2_3_induced_unitary_rep D.H_D D.cosetEquiv D.W
  refine ⟨hInd.1 D.hWNoInv, ?_⟩
  intro p hp hRet m hm
  have hStep : ∀ h ∈ D.supp p,
      Matrix.trace ((inducedUnitaryRep D.H_D D.cosetEquiv D.W).ρ (h ^ m)) =
      ∑ v ∈ D.placesAbove p,
        if D.resDeg v ∣ m then
          (D.resDeg v : ℂ) *
            Matrix.trace (D.W.ρ ((D.orbitPart p h).frobReturn (D.placeToRep p h v) ^ (m / D.resDeg v)))
        else 0 := by
    intro h hh
    rw [hInd.2 h m,
      (corollary_2_3_induced_orbit_trace_application D.H_D D.W h (D.orbitPart p h)).1 m hm]
    symm
    refine Finset.sum_bij (fun v _ => D.placeToRep p h v)
      (fun v hv => D.hPlaceToRepMem p hp hRet h hh v hv)
      (fun v₁ hv₁ v₂ hv₂ heq => D.hPlaceToRepInj p hp hRet h hh hv₁ hv₂ heq)
      (fun y hy => by
        obtain ⟨v, hv, hvy⟩ := D.hPlaceToRepSurj p hp hRet h hh y hy
        exact ⟨v, hv, hvy⟩)
      (fun v hv => by
        rw [D.hResDegMatch p hp hRet h hh v hv])
  calc (∑ h ∈ D.supp p, (D.prob p h : ℂ) *
          Matrix.trace ((inducedUnitaryRep D.H_D D.cosetEquiv D.W).ρ (h ^ m)))
      = ∑ h ∈ D.supp p, (D.prob p h : ℂ) *
          ∑ v ∈ D.placesAbove p,
            if D.resDeg v ∣ m then
              (D.resDeg v : ℂ) *
                Matrix.trace (D.W.ρ ((D.orbitPart p h).frobReturn (D.placeToRep p h v) ^ (m / D.resDeg v)))
            else 0 := Finset.sum_congr rfl fun h hh => by rw [hStep h hh]
    _ = ∑ h ∈ D.supp p, ∑ v ∈ D.placesAbove p,
          (D.prob p h : ℂ) *
            (if D.resDeg v ∣ m then
              (D.resDeg v : ℂ) *
                Matrix.trace (D.W.ρ ((D.orbitPart p h).frobReturn (D.placeToRep p h v) ^ (m / D.resDeg v)))
            else 0) := Finset.sum_congr rfl fun h _ => Finset.mul_sum _ _ _
    _ = ∑ v ∈ D.placesAbove p, ∑ h ∈ D.supp p,
          (D.prob p h : ℂ) *
            (if D.resDeg v ∣ m then
              (D.resDeg v : ℂ) *
                Matrix.trace (D.W.ρ ((D.orbitPart p h).frobReturn (D.placeToRep p h v) ^ (m / D.resDeg v)))
            else 0) := Finset.sum_comm
    _ = ∑ v ∈ D.placesAbove p,
          if D.resDeg v ∣ m then (D.resDeg v : ℂ) * D.bD v (m / D.resDeg v) else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hrp : D.ratPrime v = p := D.hPlacesRatPrime p v hv
        by_cases hdvd : D.resDeg v ∣ m
        · simp only [hdvd, ↓reduceIte, InducedFieldOrbitBridgeData.bD, hrp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => by ring
        · simp [hdvd]

/-- Defs-only wrapper of Bridge B2(b) for `Paper.Statements`. -/
theorem corollary_2_3_hInducedOrbit_bridge_export (D : InducedFieldOrbitBridgeData) :
    ∃ U : UnitaryMatrixRep D.H (D.idx * D.d),
      (∀ h : D.H, U.ρ h = inducedBlockMatrix D.H_D D.cosetEquiv D.W h) ∧
      U.fixedSubspace = ⊥ ∧
      ∀ p : ℕ, Nat.Prime p → D.isRetainedPrime p → ∀ m : ℕ, 1 ≤ m →
        (∑ h ∈ D.supp p, (D.prob p h : ℂ) * Matrix.trace (U.ρ (h ^ m))) =
        ∑ v ∈ D.placesAbove p,
          if D.resDeg v ∣ m then (D.resDeg v : ℂ) * D.bD v (m / D.resDeg v) else 0 :=
  have h := corollary_2_3_hInducedOrbit_bridge D
  ⟨inducedUnitaryRep D.H_D D.cosetEquiv D.W, fun _ => rfl, h.1, h.2⟩

/-! ============================================================================
    BRIDGE B3: Theorem 3.4 Finite-Extension Algebraic Descent
    ============================================================================ -/

/-- Any subquotient `U / W` of a completely reducible representation is completely reducible. -/
theorem isCompletelyReducible_subquotient
    {B T : Type*} [AddCommGroup T] [Module ℂ T]
    {actT : B → (T →ₗ[ℂ] T)} (hRed : IsCompletelyReducible actT)
    (U W : Submodule ℂ T) (hWLeU : W ≤ U)
    (hUInv : ∀ b : B, U.map (actT b) ≤ U)
    (hWInv : ∀ b : B, W.map (actT b) ≤ W) :
    IsCompletelyReducible (fun b : B =>
      Submodule.mapQ (W.comap U.subtype) (W.comap U.subtype)
        ((actT b).restrict (fun _ hu => hUInv b ⟨_, hu, rfl⟩))
        (fun u hu => by change actT b u.1 ∈ W; exact hWInv b ⟨u.1, hu, rfl⟩)) := by
  set W' : Submodule ℂ U := W.comap U.subtype
  let actQ : B → ((U ⧸ W') →ₗ[ℂ] (U ⧸ W')) := fun b =>
    Submodule.mapQ W' W'
      ((actT b).restrict (fun _ hu => hUInv b ⟨_, hu, rfl⟩))
      (fun u hu => by change actT b u.1 ∈ W; exact hWInv b ⟨u.1, hu, rfl⟩)
  intro S hSInv
  let V : Submodule ℂ T := (S.comap (Submodule.mkQ W')).map U.subtype
  have hWLeV : W ≤ V := by
    intro w hw
    refine ⟨⟨w, hWLeU hw⟩, ?_, rfl⟩
    change Submodule.Quotient.mk ⟨w, hWLeU hw⟩ ∈ S
    have h0 : (Submodule.Quotient.mk ⟨w, hWLeU hw⟩ : U ⧸ W') = 0 :=
      (Submodule.Quotient.mk_eq_zero W').mpr hw
    rw [h0]; exact S.zero_mem
  have hVLeU : V ≤ U := by
    rintro _ ⟨u, _, rfl⟩; exact u.2
  have hVInv : ∀ b : B, V.map (actT b) ≤ V := by
    intro b
    rintro _ ⟨_, ⟨u, huS, rfl⟩, rfl⟩
    refine ⟨⟨actT b u.1, hUInv b ⟨u.1, u.2, rfl⟩⟩, ?_, rfl⟩
    change Submodule.Quotient.mk ⟨actT b u.1, _⟩ ∈ S
    have hq : actQ b (Submodule.Quotient.mk u) = Submodule.Quotient.mk ⟨actT b u.1, hUInv b ⟨u.1, u.2, rfl⟩⟩ := rfl
    rw [← hq]
    exact hSInv b ⟨Submodule.Quotient.mk u, huS, rfl⟩
  obtain ⟨C, hCInv, hCompl⟩ := hRed V hVInv
  let C_U : Submodule ℂ U := C.comap U.subtype
  let S' : Submodule ℂ (U ⧸ W') := C_U.map (Submodule.mkQ W')
  refine ⟨S', ?_, ?_⟩
  · intro b
    rintro _ ⟨_, ⟨u, huC, rfl⟩, rfl⟩
    refine ⟨⟨actT b u.1, hUInv b ⟨u.1, u.2, rfl⟩⟩, ?_, rfl⟩
    exact hCInv b ⟨u.1, huC, rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxS hxS'
      rcases hxS' with ⟨u, huC, rfl⟩
      have huV : u.1 ∈ V := ⟨u, hxS, rfl⟩
      have hu0 : u.1 = 0 := (Submodule.disjoint_def.mp hCompl.disjoint) u.1 huV huC
      have huSub : u = 0 := Subtype.ext hu0
      rw [huSub, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective W' x
      have hmem : u.1 ∈ V ⊔ C := by rw [hCompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨v, hvV, c, hcC, hvc⟩
      rcases hvV with ⟨u₁, hu₁S, rfl⟩
      have hcU : c ∈ U := by
        have : c = u.1 - u₁.1 := eq_sub_of_add_eq' hvc
        rw [this]; exact U.sub_mem u.2 u₁.2
      have hu_eq : u = u₁ + ⟨c, hcU⟩ := Subtype.ext hvc.symm
      rw [hu_eq, Submodule.Quotient.mk_add]
      exact Submodule.add_mem_sup hu₁S ⟨⟨c, hcU⟩, hcC, rfl⟩

/-- Complete reducibility is preserved by `ℂ`-linear equivalences intertwining actions. -/
private lemma isCompletelyReducible_of_equiv
    {G V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {act₁ : G → (V₁ →ₗ[ℂ] V₁)} {act₂ : G → (V₂ →ₗ[ℂ] V₂)}
    (e : V₁ ≃ₗ[ℂ] V₂) (hInter : ∀ g x, e (act₁ g x) = act₂ g (e x))
    (hRed : IsCompletelyReducible act₁) :
    IsCompletelyReducible act₂ := by
  intro W hWInv
  let W₁ : Submodule ℂ V₁ := W.comap e.toLinearMap
  have hW₁Inv : ∀ g, W₁.map (act₁ g) ≤ W₁ := by
    intro g
    rintro _ ⟨x, hx, rfl⟩
    change e (act₁ g x) ∈ W
    rw [hInter g x]
    exact hWInv g ⟨e x, hx, rfl⟩
  obtain ⟨C₁, hC₁Inv, hCompl₁⟩ := hRed W₁ hW₁Inv
  refine ⟨C₁.map e.toLinearMap, ?_, ?_⟩
  · intro g
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨act₁ g x, hC₁Inv g ⟨x, hx, rfl⟩, hInter g x⟩
  · refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro y hyW ⟨x, hxC, rfl⟩
      have hxW₁ : x ∈ W₁ := hyW
      have hx0 : x = 0 := (Submodule.disjoint_def.mp hCompl₁.disjoint) x hxW₁ hxC
      rw [hx0, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro y _
      have hmem : e.symm y ∈ W₁ ⊔ C₁ := by rw [hCompl₁.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨w, hw, c, hc, hwc⟩
      have hy : y = e w + e c := by
        calc y = e (e.symm y) := (e.apply_symm_apply y).symm
          _ = e (w + c) := by rw [← hwc]
          _ = e w + e c := map_add e w c
      rw [hy]
      exact Submodule.add_mem_sup hw ⟨c, hc, rfl⟩

/-- Complete reducibility is preserved by direct products `V₁ × V₂`. -/
private lemma isCompletelyReducible_prod
    {G V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {act₁ : G → (V₁ →ₗ[ℂ] V₁)} {act₂ : G → (V₂ →ₗ[ℂ] V₂)}
    (h₁ : IsCompletelyReducible act₁) (h₂ : IsCompletelyReducible act₂) :
    IsCompletelyReducible (fun g => LinearMap.prodMap (act₁ g) (act₂ g)) := by
  intro W hWInv
  let W₁ : Submodule ℂ V₁ := W.comap (LinearMap.inl ℂ V₁ V₂)
  let W₂ : Submodule ℂ V₂ := W.map (LinearMap.snd ℂ V₁ V₂)
  have hW₁Inv : ∀ g, W₁.map (act₁ g) ≤ W₁ := by
    intro g
    rintro _ ⟨v₁, hv₁, rfl⟩
    have hmem := hWInv g ⟨(v₁, 0), hv₁, rfl⟩
    simpa [W₁] using hmem
  have hW₂Inv : ∀ g, W₂.map (act₂ g) ≤ W₂ := by
    intro g
    rintro _ ⟨_, ⟨⟨v₁, v₂⟩, hv, rfl⟩, rfl⟩
    exact ⟨(act₁ g v₁, act₂ g v₂), hWInv g ⟨(v₁, v₂), hv, rfl⟩, rfl⟩
  obtain ⟨C₁, hC₁Inv, hCompl₁⟩ := h₁ W₁ hW₁Inv
  obtain ⟨C₂, hC₂Inv, hCompl₂⟩ := h₂ W₂ hW₂Inv
  let C : Submodule ℂ (V₁ × V₂) :=
    C₁.map (LinearMap.inl ℂ V₁ V₂) ⊔ C₂.map (LinearMap.inr ℂ V₁ V₂)
  refine ⟨C, ?_, ?_⟩
  · intro g
    rintro _ ⟨x, hxC, rfl⟩
    rcases Submodule.mem_sup.mp hxC with ⟨_, ⟨c₁, hc₁, rfl⟩, _, ⟨c₂, hc₂, rfl⟩, rfl⟩
    have h1 : (act₁ g c₁, (0 : V₂)) ∈ C₁.map (LinearMap.inl ℂ V₁ V₂) :=
      ⟨act₁ g c₁, hC₁Inv g ⟨c₁, hc₁, rfl⟩, rfl⟩
    have h2 : ((0 : V₁), act₂ g c₂) ∈ C₂.map (LinearMap.inr ℂ V₁ V₂) :=
      ⟨act₂ g c₂, hC₂Inv g ⟨c₂, hc₂, rfl⟩, rfl⟩
    have hsum : (LinearMap.prodMap (act₁ g) (act₂ g))
        (LinearMap.inl ℂ V₁ V₂ c₁ + LinearMap.inr ℂ V₁ V₂ c₂) =
        (act₁ g c₁, (0 : V₂)) + ((0 : V₁), act₂ g c₂) := by
      simp [LinearMap.prodMap_apply, LinearMap.inl_apply, LinearMap.inr_apply]
    rw [hsum]
    exact Submodule.add_mem_sup h1 h2
  · refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxW hxC
      rcases Submodule.mem_sup.mp hxC with ⟨_, ⟨c₁, hc₁, rfl⟩, _, ⟨c₂, hc₂, rfl⟩, rfl⟩
      have hxEq : LinearMap.inl ℂ V₁ V₂ c₁ + LinearMap.inr ℂ V₁ V₂ c₂ = (c₁, c₂) := by
        simp [LinearMap.inl_apply, LinearMap.inr_apply]
      rw [hxEq] at hxW ⊢
      have hc₂W₂ : c₂ ∈ W₂ := ⟨(c₁, c₂), hxW, rfl⟩
      have hc₂0 : c₂ = 0 := (Submodule.disjoint_def.mp hCompl₂.disjoint) c₂ hc₂W₂ hc₂
      rw [hc₂0] at hxW ⊢
      have hc₁W₁ : c₁ ∈ W₁ := hxW
      have hc₁0 : c₁ = 0 := (Submodule.disjoint_def.mp hCompl₁.disjoint) c₁ hc₁W₁ hc₁
      rw [hc₁0]; rfl
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨v₁, v₂⟩ _
      have hv₂ : v₂ ∈ W₂ ⊔ C₂ := by rw [hCompl₂.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hv₂ with ⟨w₂, ⟨⟨x₁, y₂⟩, hxW, hy₂⟩, c₂, hc₂, hv₂eq⟩
      dsimp only [LinearMap.snd_apply] at hy₂
      subst hy₂
      have hv₁ : v₁ - x₁ ∈ W₁ ⊔ C₁ := by rw [hCompl₁.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hv₁ with ⟨w₁, hw₁, c₁, hc₁, hv₁eq⟩
      have hdecomp : (v₁, v₂) = ((x₁, y₂) + (w₁, 0)) + ((c₁, 0) + (0, c₂)) := by
        ext
        · dsimp
          have h1 : x₁ + w₁ + c₁ = v₁ := by
            have := congrArg (x₁ + ·) hv₁eq
            simpa [add_assoc] using this
          rw [add_zero]
          exact h1.symm
        · dsimp
          rw [add_zero, zero_add, hv₂eq]
      rw [hdecomp]
      exact Submodule.add_mem_sup (W.add_mem hxW hw₁)
        (Submodule.add_mem_sup ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩)

/-- Complete reducibility is preserved by finite coordinatewise products `Fin n → M`. -/
private lemma isCompletelyReducible_fin_pi
    {G M : Type*} [AddCommGroup M] [Module ℂ M] :
    ∀ (n : ℕ) (act : Fin n → G → (M →ₗ[ℂ] M)),
      (∀ i, IsCompletelyReducible (act i)) →
      IsCompletelyReducible (fun g =>
        { toFun := fun f i => act i g (f i)
          map_add' := fun f₁ f₂ => by funext i; exact map_add (act i g) (f₁ i) (f₂ i)
          map_smul' := fun r f => by funext i; exact map_smul (act i g) r (f i) })
  | 0, _, _ => by
    intro W _
    refine ⟨⊥, fun _ => by simp, ?_⟩
    have hW : W = ⊤ := by
      rw [eq_top_iff]
      intro f _
      have hf : f = 0 := funext fun i => Fin.elim0 i
      rw [hf]; exact W.zero_mem
    rw [hW]; exact isCompl_top_bot
  | n + 1, act, hRed => by
    let e : (M × (Fin n → M)) ≃ₗ[ℂ] (Fin (n + 1) → M) :=
      { toFun := fun p => Fin.cons p.1 p.2
        map_add' := fun p q => by
          funext i; refine Fin.cases rfl (fun j => rfl) i
        map_smul' := fun r p => by
          funext i; refine Fin.cases rfl (fun j => rfl) i
        invFun := fun f => (f 0, fun j => f j.succ)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => by
          funext i; refine Fin.cases rfl (fun j => rfl) i }
    have hTail := isCompletelyReducible_fin_pi n (fun j => act j.succ) (fun j => hRed j.succ)
    have hProd := isCompletelyReducible_prod (hRed 0) hTail
    refine isCompletelyReducible_of_equiv e (fun g p => ?_) hProd
    funext i
    refine Fin.cases rfl (fun j => rfl) i

/-- Finite-index induction from a normal subgroup `B ⊴ K_D` preserves complete reducibility
(proved via coset-twisted direct-sum decomposition of `Res_B(Ind_B^{K_D} M)` and Maschke
averaging over the finite quotient `K_D ⧸ B`). -/
theorem isCompletelyReducible_frobIndAct
    {K_D M : Type*} [Group K_D] [AddCommGroup M] [Module ℂ M]
    (B : Subgroup K_D) [B.Normal] [Finite (K_D ⧸ B)]
    (actB : B → (M →ₗ[ℂ] M))
    (hActBOne : ∀ x, actB 1 x = x)
    (hActBMul : ∀ b₁ b₂ x, actB (b₁ * b₂) x = actB b₁ (actB b₂ x))
    (hRedB : IsCompletelyReducible actB) :
    IsCompletelyReducible (frobIndAct B actB) := by
  classical
  let : Fintype (K_D ⧸ B) := Fintype.ofFinite _
  -- Step 1: Prove Res_B(FrobIndSpace B actB) is completely reducible
  have hResBRed : IsCompletelyReducible (fun b : B => frobIndAct B actB (b : K_D)) := by
    let n := Fintype.card (K_D ⧸ B)
    let eQ : Fin n ≃ (K_D ⧸ B) := (Fintype.equivFin (K_D ⧸ B)).symm
    let conjB : Fin n → B → B := fun i b =>
      ⟨(Quotient.out (eQ i))⁻¹ * (b : K_D) * Quotient.out (eQ i), by
        have h := Subgroup.Normal.conj_mem' (inferInstance : B.Normal) (b : K_D) b.2 (Quotient.out (eQ i))
        simpa [mul_assoc] using h⟩
    have hConjRed : ∀ i : Fin n, IsCompletelyReducible (fun b : B => actB (conjB i b)) := by
      intro i W hWInv
      have hWInvOrig : ∀ b : B, W.map (actB b) ≤ W := by
        intro b
        let b' : B := ⟨Quotient.out (eQ i) * (b : K_D) * (Quotient.out (eQ i))⁻¹,
          Subgroup.Normal.conj_mem (inferInstance : B.Normal) (b : K_D) b.2 (Quotient.out (eQ i))⟩
        have hEq : conjB i b' = b := by ext; dsimp [conjB, b']; group
        simpa [hEq] using hWInv b'
      obtain ⟨C, hCInv, hCompl⟩ := hRedB W hWInvOrig
      exact ⟨C, fun b => hCInv (conjB i b), hCompl⟩
    have hPiRed := isCompletelyReducible_fin_pi n (fun i b => actB (conjB i b)) hConjRed
    let evalIso : FrobIndSpace B actB ≃ₗ[ℂ] (Fin n → M) :=
      { toFun := fun f i => f.1 (Quotient.out (eQ i))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v =>
          ⟨fun k =>
            let q : K_D ⧸ B := QuotientGroup.mk k
            let b : B := ⟨(Quotient.out q)⁻¹ * k, QuotientGroup.eq.mp (QuotientGroup.out_eq' q)⟩
            actB b⁻¹ (v (eQ.symm q)),
          fun k b₀ => by
            let q : K_D ⧸ B := QuotientGroup.mk k
            let q' : K_D ⧸ B := QuotientGroup.mk (k * (b₀ : K_D))
            have hq : q' = q := by
              change (QuotientGroup.mk (k * (b₀ : K_D)) : K_D ⧸ B) = QuotientGroup.mk k
              rw [QuotientGroup.eq]
              have : (k * (b₀ : K_D))⁻¹ * k = (b₀ : K_D)⁻¹ := by group
              rw [this]; exact B.inv_mem b₀.2
            let b₁ : B := ⟨(Quotient.out q)⁻¹ * k, QuotientGroup.eq.mp (QuotientGroup.out_eq' q)⟩
            let b₂ : B := ⟨(Quotient.out q')⁻¹ * (k * (b₀ : K_D)),
              QuotientGroup.eq.mp (QuotientGroup.out_eq' q')⟩
            have hb₂ : b₂ = b₁ * b₀ := by
              ext
              change (Quotient.out q')⁻¹ * (k * (b₀ : K_D)) = ((Quotient.out q)⁻¹ * k) * (b₀ : K_D)
              rw [hq, mul_assoc]
            change actB b₂⁻¹ (v (eQ.symm q')) = actB b₀⁻¹ (actB b₁⁻¹ (v (eQ.symm q)))
            rw [hq, hb₂, mul_inv_rev, hActBMul]⟩
        left_inv := fun f => by
          apply Subtype.ext
          funext k
          let q : K_D ⧸ B := QuotientGroup.mk k
          let b : B := ⟨(Quotient.out q)⁻¹ * k, QuotientGroup.eq.mp (QuotientGroup.out_eq' q)⟩
          have hk : Quotient.out q * (b : K_D) = k := by dsimp [b]; group
          change actB b⁻¹ (f.1 (Quotient.out (eQ (eQ.symm q)))) = f.1 k
          rw [eQ.apply_symm_apply, ← f.2 (Quotient.out q) b, hk]
        right_inv := fun v => by
          funext i
          let q := eQ i
          let q' : K_D ⧸ B := QuotientGroup.mk (Quotient.out q)
          have hq : q' = q := QuotientGroup.out_eq' q
          let b₁ : B := ⟨(Quotient.out q')⁻¹ * Quotient.out q,
            QuotientGroup.eq.mp (QuotientGroup.out_eq' q')⟩
          have hb₁ : b₁ = 1 := by
            ext
            change (Quotient.out q')⁻¹ * Quotient.out q = 1
            rw [hq, inv_mul_cancel]
          change actB b₁⁻¹ (v (eQ.symm q')) = v i
          rw [hb₁, inv_one, hActBOne, hq, eQ.symm_apply_apply] }
    refine isCompletelyReducible_of_equiv evalIso.symm (fun b v => ?_) hPiRed
    apply evalIso.injective
    rw [evalIso.apply_symm_apply]
    funext i
    symm
    have hmul : (b : K_D)⁻¹ * Quotient.out (eQ i) =
        Quotient.out (eQ i) * ((conjB i b)⁻¹ : B) := by
      dsimp [conjB]; simp [mul_assoc]
    have hf := (evalIso.symm v).2 (Quotient.out (eQ i)) (conjB i b)⁻¹
    change (evalIso.symm v).1 ((b : K_D)⁻¹ * Quotient.out (eQ i)) = actB (conjB i b) (v i)
    rw [hmul, hf, inv_inv]
    have hev : (evalIso.symm v).1 (Quotient.out (eQ i)) = v i :=
      congrFun (evalIso.apply_symm_apply v) i
    rw [hev]
  -- Step 2: Maschke averaging over the finite quotient K_D ⧸ B
  have hActIndOne : ∀ x : FrobIndSpace B actB, frobIndAct B actB 1 x = x := fun x => by
    apply Subtype.ext; funext k; simp [frobIndAct]
  have hActIndMul : ∀ g₁ g₂ (x : FrobIndSpace B actB),
      frobIndAct B actB (g₁ * g₂) x = frobIndAct B actB g₁ (frobIndAct B actB g₂ x) := fun g₁ g₂ x => by
    apply Subtype.ext; funext k; simp [frobIndAct, mul_assoc]
  intro W hWInv
  obtain ⟨W₀, hW₀InvB, hComplB⟩ := hResBRed W (fun b => hWInv (b : K_D))
  let eSplit : (W × W₀) ≃ₗ[ℂ] FrobIndSpace B actB :=
    Submodule.prodEquivOfIsCompl W W₀ hComplB
  let proj : FrobIndSpace B actB →ₗ[ℂ] FrobIndSpace B actB :=
    W.subtype.comp ((LinearMap.fst ℂ W W₀).comp eSplit.symm.toLinearMap)
  have hProjMem : ∀ x, proj x ∈ W := fun x => ((eSplit.symm x).1).2
  have hProjId : ∀ w ∈ W, proj w = w := fun w hw => by
    have hEq : eSplit.symm w = (⟨w, hw⟩, 0) := by
      apply eSplit.injective
      rw [eSplit.apply_symm_apply]
      change w = w + 0
      rw [add_zero]
    simp [proj, hEq]
  have hProjEquivB : ∀ (b : B) (x : FrobIndSpace B actB),
      proj (frobIndAct B actB (b : K_D) x) = frobIndAct B actB (b : K_D) (proj x) := by
    intro b x
    obtain ⟨⟨w, w₀⟩, rfl⟩ := eSplit.surjective x
    have hwB : frobIndAct B actB (b : K_D) w.1 ∈ W := hWInv (b : K_D) ⟨w.1, w.2, rfl⟩
    have hw₀B : frobIndAct B actB (b : K_D) w₀.1 ∈ W₀ := hW₀InvB b ⟨w₀.1, w₀.2, rfl⟩
    have hsplit : frobIndAct B actB (b : K_D) (eSplit (w, w₀)) =
        eSplit (⟨frobIndAct B actB (b : K_D) w.1, hwB⟩,
                ⟨frobIndAct B actB (b : K_D) w₀.1, hw₀B⟩) := by
      change frobIndAct B actB (b : K_D) (w.1 + w₀.1) = _
      rw [map_add]; rfl
    rw [hsplit]
    simp [proj]
  have hConjWellDef : ∀ (k : K_D) (b : B) (x : FrobIndSpace B actB),
      frobIndAct B actB (k * (b : K_D)) (proj (frobIndAct B actB (k * (b : K_D))⁻¹ x)) =
      frobIndAct B actB k (proj (frobIndAct B actB k⁻¹ x)) := by
    intro k b x
    rw [mul_inv_rev, hActIndMul (b : K_D)⁻¹ k⁻¹,
      show ((b : K_D)⁻¹) = ((b⁻¹ : B) : K_D) from rfl,
      hProjEquivB b⁻¹, hActIndMul k (b : K_D), ← hActIndMul (b : K_D) ((b⁻¹ : B) : K_D),
      show (b : K_D) * ((b⁻¹ : B) : K_D) = 1 from mul_inv_cancel (b : K_D),
      hActIndOne]
  have hcard_ne : (Fintype.card (K_D ⧸ B) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let avgProj : FrobIndSpace B actB →ₗ[ℂ] FrobIndSpace B actB :=
    (Fintype.card (K_D ⧸ B) : ℂ)⁻¹ •
      ∑ q : K_D ⧸ B,
        (frobIndAct B actB (Quotient.out q)).comp
          (proj.comp (frobIndAct B actB (Quotient.out q)⁻¹))
  have hAvgApply : ∀ x : FrobIndSpace B actB,
      avgProj x = (Fintype.card (K_D ⧸ B) : ℂ)⁻¹ • ∑ q : K_D ⧸ B,
        frobIndAct B actB (Quotient.out q) (proj (frobIndAct B actB (Quotient.out q)⁻¹ x)) := by
    intro x
    simp only [avgProj, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  have hAvgMem : ∀ x, avgProj x ∈ W := by
    intro x
    rw [hAvgApply]
    refine W.smul_mem _ (W.sum_mem fun q _ => ?_)
    exact hWInv (Quotient.out q) ⟨_, hProjMem _, rfl⟩
  have hAvgId : ∀ w ∈ W, avgProj w = w := by
    intro w hw
    rw [hAvgApply]
    have hterm : ∀ q : K_D ⧸ B,
        frobIndAct B actB (Quotient.out q) (proj (frobIndAct B actB (Quotient.out q)⁻¹ w)) = w := by
      intro q
      have hwq : frobIndAct B actB (Quotient.out q)⁻¹ w ∈ W :=
        hWInv (Quotient.out q)⁻¹ ⟨w, hw, rfl⟩
      rw [hProjId _ hwq, ← hActIndMul, mul_inv_cancel, hActIndOne]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  have hAvgEquiv : ∀ (g : K_D) (x : FrobIndSpace B actB),
      avgProj (frobIndAct B actB g x) = frobIndAct B actB g (avgProj x) := by
    intro g x
    rw [hAvgApply, hAvgApply, map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (MulAction.toPerm g)]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hcos : (QuotientGroup.mk (g * Quotient.out q) : K_D ⧸ B) =
        QuotientGroup.mk (Quotient.out (g • q)) := by
      change g • (QuotientGroup.mk (Quotient.out q) : K_D ⧸ B) = _
      rw [QuotientGroup.out_eq', QuotientGroup.out_eq']
    let b : B := ⟨(g * Quotient.out q)⁻¹ * Quotient.out (g • q), QuotientGroup.eq.mp hcos⟩
    have hOut : Quotient.out (g • q) = (g * Quotient.out q) * (b : K_D) := by
      dsimp [b]; group
    change frobIndAct B actB (Quotient.out (g • q))
      (proj (frobIndAct B actB (Quotient.out (g • q))⁻¹ (frobIndAct B actB g x))) =
      frobIndAct B actB g (frobIndAct B actB (Quotient.out q) (proj (frobIndAct B actB (Quotient.out q)⁻¹ x)))
    rw [hOut, hConjWellDef (g * Quotient.out q) b (frobIndAct B actB g x),
      mul_inv_rev, hActIndMul (Quotient.out q)⁻¹ g⁻¹, ← hActIndMul g⁻¹ g,
      inv_mul_cancel, hActIndOne, hActIndMul g (Quotient.out q)]
  refine ⟨LinearMap.ker avgProj, ?_, ?_⟩
  · intro g
    rintro _ ⟨x, hx, rfl⟩
    change avgProj (frobIndAct B actB g x) = 0
    rw [hAvgEquiv g x, hx, map_zero]
  · refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxW hxK
      have h1 : avgProj x = x := hAvgId x hxW
      have h2 : avgProj x = 0 := hxK
      exact h1.symm.trans h2
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hdecomp : x = avgProj x + (x - avgProj x) := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup (hAvgMem x) ?_
      change avgProj (x - avgProj x) = 0
      rw [map_sub, hAvgId (avgProj x) (hAvgMem x), sub_self]

/-- Any nonzero vector in a `ℂ`-vector space is separated from `0` by a `ℂ`-linear functional. -/
private lemma exists_linearFunctional_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : V) (hv : v ≠ 0) : ∃ φ : V →ₗ[ℂ] ℂ, φ v ≠ 0 := by
  let L : Submodule ℂ V := Submodule.span ℂ {v}
  obtain ⟨C, hCompl⟩ := Submodule.exists_isCompl L
  let eS : (L × C) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl L C hCompl
  let eL : ℂ ≃ₗ[ℂ] L :=
    LinearEquiv.ofBijective
      { toFun := fun c => ⟨c • v, Submodule.smul_mem L c (Submodule.subset_span rfl)⟩
        map_add' := fun a b => Subtype.ext (add_smul a b v)
        map_smul' := fun r a => Subtype.ext (mul_smul r a v) }
      ⟨fun a b hab => by
        have h1 : (a - b) • v = 0 := by
          have := congrArg Subtype.val hab
          dsimp at this
          rw [sub_smul, this, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv),
       fun ⟨y, hy⟩ => by
        rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
        exact ⟨c, rfl⟩⟩
  let φ : V →ₗ[ℂ] ℂ := eL.symm.toLinearMap.comp ((LinearMap.fst ℂ L C).comp eS.symm.toLinearMap)
  refine ⟨φ, ?_⟩
  have hvL : v ∈ L := Submodule.subset_span rfl
  have heS : eS.symm v = (⟨v, hvL⟩, 0) := by
    apply eS.injective
    rw [eS.apply_symm_apply]
    change v = v + 0
    rw [add_zero]
  have heL : eL.symm ⟨v, hvL⟩ = 1 := by
    apply eL.injective
    rw [eL.apply_symm_apply]
    apply Subtype.ext
    change v = (1 : ℂ) • v
    rw [one_smul]
  simp [φ, heS, heL]

/-- Bridge B3 main theorem (Theorem 3.4 finite-extension descent):
from `D : FiniteExtensionDescentContext` (with abstract group `K_D`; algebraicity is external)
and the supplied matrix-coefficient density implication `hZariskiDense` on
`Ind_space := FrobIndSpace D.B D.actB`, CONSTRUCTS:
- `Ind_space := FrobIndSpace D.B D.actB`, `actInd := frobIndAct D.B D.actB`,
- the canonical injective `Γ_D`-equivariant Frobenius embedding `emb : D.M_space →ₗ[ℂ] Ind_space`,
- an abstract `K_D`-action `actKD : K_D → (D.M_space →ₗ[ℂ] D.M_space)` extending `D.actΓD`,
AND PROVES:
1. `IsCompletelyReducible actInd` (via subquotient + finite-index Maschke averaging over `K_D ⧸ B`),
2. `Function.Injective emb` and `K_D`-equivariance `emb (actKD k x) = actInd k (emb x)`,
3. `actKD (D.ι g) x = D.actΓD g x` (and `actKD (D.ι g ^ j) = D.actΓD (g ^ j)` for all `j`),
4. `IsCompletelyReducible actKD` AND `IsCompletelyReducible D.actΓD`,
5. `linearFixedSubspace actKD = linearFixedSubspace D.actΓD`. -/
theorem theorem_3_4_finite_extension_descent_bridge (D : FiniteExtensionDescentContext)
    (hZariskiDense : ∀ (f : FrobIndSpace D.B D.actB) (φ : FrobIndSpace D.B D.actB →ₗ[ℂ] ℂ),
      (∀ g : D.Γ_D, φ (frobIndAct D.B D.actB (D.ι g) f) = φ f) →
      ∀ k : D.K_D, φ (frobIndAct D.B D.actB k f) = φ f) :
    let Ind_space := FrobIndSpace D.B D.actB
    let actInd := frobIndAct D.B D.actB
    ∃ (emb : D.M_space →ₗ[ℂ] Ind_space) (actKD : D.K_D → (D.M_space →ₗ[ℂ] D.M_space)),
      Function.Injective emb ∧
      (∀ x, actKD 1 x = x) ∧
      (∀ k₁ k₂ x, actKD (k₁ * k₂) x = actKD k₁ (actKD k₂ x)) ∧
      (∀ g x, actKD (D.ι g) x = D.actΓD g x) ∧
      (∀ (g : D.Γ_D) (j : ℕ), actKD (D.ι g ^ j) = D.actΓD (g ^ j)) ∧
      (∀ k x, emb (actKD k x) = actInd k (emb x)) ∧
      (∀ g x, emb (D.actΓD g x) = actInd (D.ι g) (emb x)) ∧
      IsCompletelyReducible actInd ∧
      IsCompletelyReducible actKD ∧
      IsCompletelyReducible D.actΓD ∧
      linearFixedSubspace actKD = linearFixedSubspace D.actΓD := by
  classical
  -- Helper: matrix-coefficient Zariski density implies stability of any ι(Γ_D)-invariant submodule
  have hSubDense : ∀ S : Submodule ℂ (FrobIndSpace D.B D.actB),
      (∀ g : D.Γ_D, S.map (frobIndAct D.B D.actB (D.ι g)) ≤ S) →
      ∀ k : D.K_D, S.map (frobIndAct D.B D.actB k) ≤ S := by
    intro S hSInv k
    rintro _ ⟨f, hfS, rfl⟩
    by_contra hNotMem
    have hqNe : (Submodule.Quotient.mk (frobIndAct D.B D.actB k f) :
        FrobIndSpace D.B D.actB ⧸ S) ≠ 0 := by
      intro h0
      exact hNotMem ((Submodule.Quotient.mk_eq_zero S).mp h0)
    obtain ⟨ψ, hψNe⟩ := exists_linearFunctional_ne_zero
      (Submodule.Quotient.mk (frobIndAct D.B D.actB k f) : FrobIndSpace D.B D.actB ⧸ S) hqNe
    let φ : FrobIndSpace D.B D.actB →ₗ[ℂ] ℂ := ψ.comp (Submodule.mkQ S)
    have hφZero : ∀ s ∈ S, φ s = 0 := fun s hs => by
      simp [φ, (Submodule.Quotient.mk_eq_zero S).mpr hs]
    have hφΓ : ∀ g : D.Γ_D, φ (frobIndAct D.B D.actB (D.ι g) f) = φ f := fun g => by
      rw [hφZero _ (hSInv g ⟨f, hfS, rfl⟩), hφZero f hfS]
    have hφk := hZariskiDense f φ hφΓ k
    rw [hφZero f hfS] at hφk
    exact hψNe (by simpa [φ] using hφk)
  -- Helper: matrix-coefficient Zariski density implies every ι(Γ_D)-fixed vector is K_D-fixed
  have hVecDense : ∀ f : FrobIndSpace D.B D.actB,
      (∀ g : D.Γ_D, frobIndAct D.B D.actB (D.ι g) f = f) →
      ∀ k : D.K_D, frobIndAct D.B D.actB k f = f := by
    intro f hfΓ k
    by_contra hNe
    have hsubNe : frobIndAct D.B D.actB k f - f ≠ 0 := sub_ne_zero.mpr hNe
    obtain ⟨φ, hφNe⟩ := exists_linearFunctional_ne_zero (frobIndAct D.B D.actB k f - f) hsubNe
    have hφk := hZariskiDense f φ (fun g => by rw [hfΓ g]) k
    have h0 : φ (frobIndAct D.B D.actB k f - f) = 0 := by rw [map_sub, hφk, sub_self]
    exact hφNe h0
  -- Step 1: Properties of D.actB
  have hActBOne : ∀ x : D.M_space, D.actB 1 x = x := fun x => by
    dsimp only [FiniteExtensionDescentContext.actB, LinearMap.comp_apply, LinearEquiv.coe_coe]
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective (D.W_sub.comap D.U_sub.subtype) (D.isoSubquot x)
    rw [← hu]
    have hq :
        Submodule.mapQ (D.W_sub.comap D.U_sub.subtype) (D.W_sub.comap D.U_sub.subtype)
          ((D.actT 1).restrict (fun _ hu' => D.hUInv 1 ⟨_, hu', rfl⟩))
          (fun u' hu' => by change D.actT 1 u'.1 ∈ D.W_sub; exact D.hWInv 1 ⟨u'.1, hu', rfl⟩)
          (Submodule.Quotient.mk u) = Submodule.Quotient.mk u := by
      rw [Submodule.mapQ_apply]
      congr 1
      apply Subtype.ext
      exact D.hActTOne u.1
    rw [hq, hu, D.isoSubquot.symm_apply_apply]
  have hActBMul : ∀ b₁ b₂ (x : D.M_space), D.actB (b₁ * b₂) x = D.actB b₁ (D.actB b₂ x) := fun b₁ b₂ x => by
    dsimp only [FiniteExtensionDescentContext.actB, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [D.isoSubquot.apply_symm_apply]
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective (D.W_sub.comap D.U_sub.subtype) (D.isoSubquot x)
    rw [← hu]
    congr 1
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply]
    congr 1
    apply Subtype.ext
    exact D.hActTMul b₁ b₂ u.1
  have hActBCompat : ∀ (g : D.Γ_D) (hg : D.ι g ∈ D.B) (x : D.M_space),
      D.actB ⟨D.ι g, hg⟩ x = D.actΓD g x := fun g hg x => by
    dsimp only [FiniteExtensionDescentContext.actB, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← D.hResCompat g hg x, D.isoSubquot.symm_apply_apply]
  have hRedB : IsCompletelyReducible D.actB := by
    have hSubQ := isCompletelyReducible_subquotient D.hReductiveT D.U_sub D.W_sub D.hWLeU D.hUInv D.hWInv
    exact isCompletelyReducible_of_equiv D.isoSubquot.symm
      (fun b q => by
        dsimp only [FiniteExtensionDescentContext.actB, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [D.isoSubquot.apply_symm_apply]) hSubQ
  -- Step 2: Complete reducibility of frobIndAct D.B D.actB
  have hRedInd : IsCompletelyReducible (frobIndAct D.B D.actB) :=
    isCompletelyReducible_frobIndAct D.B D.actB hActBOne hActBMul hRedB
  -- Step 3: Canonical Frobenius embedding emb : D.M_space →ₗ[ℂ] FrobIndSpace D.B D.actB
  have hWellDef : ∀ (g₁ g₂ : D.Γ_D) (b₁ b₂ : D.B) (x : D.M_space),
      D.ι g₁ * (b₁ : D.K_D) = D.ι g₂ * (b₂ : D.K_D) →
      D.actB b₁⁻¹ (D.actΓD g₁⁻¹ x) = D.actB b₂⁻¹ (D.actΓD g₂⁻¹ x) := by
    intro g₁ g₂ b₁ b₂ x heq
    have hι : D.ι (g₂⁻¹ * g₁) = (b₂ * b₁⁻¹ : D.B) := by
      rw [map_mul, map_inv]
      have h1 := congrArg (fun z => (D.ι g₂)⁻¹ * z * (b₁ : D.K_D)⁻¹) heq
      simpa [mul_assoc] using h1
    have hmem : D.ι (g₂⁻¹ * g₁) ∈ D.B := by rw [hι]; exact (b₂ * b₁⁻¹).2
    have hEl : (⟨D.ι (g₂⁻¹ * g₁), hmem⟩ : D.B) = b₂ * b₁⁻¹ := Subtype.ext hι
    have hΓ : D.actΓD g₁⁻¹ x = D.actB (b₁ * b₂⁻¹) (D.actΓD g₂⁻¹ x) := by
      have hinv : g₁⁻¹ = (g₂⁻¹ * g₁)⁻¹ * g₂⁻¹ := by group
      rw [hinv, D.hActΓDMul]
      have hmemInv : D.ι (g₂⁻¹ * g₁)⁻¹ ∈ D.B := by rw [map_inv]; exact D.B.inv_mem hmem
      rw [← hActBCompat (g₂⁻¹ * g₁)⁻¹ hmemInv]
      have hElInv : (⟨D.ι (g₂⁻¹ * g₁)⁻¹, hmemInv⟩ : D.B) = b₁ * b₂⁻¹ := by
        apply Subtype.ext
        change D.ι (g₂⁻¹ * g₁)⁻¹ = (b₁ * b₂⁻¹ : D.B)
        rw [map_inv, hι]
        change ((b₂ * b₁⁻¹ : D.B) : D.K_D)⁻¹ = ((b₁ * b₂⁻¹ : D.B) : D.K_D)
        simp [mul_inv_rev]
      rw [hElInv]
    rw [hΓ, ← hActBMul]
    have hprod : b₁⁻¹ * (b₁ * b₂⁻¹) = b₂⁻¹ := by group
    rw [hprod]
  let chooseG : D.K_D → D.Γ_D := fun k => (D.hCosetSurj k).choose
  let chooseB : D.K_D → D.B := fun k => (D.hCosetSurj k).choose_spec.choose
  have hChooseEq : ∀ k : D.K_D, k = D.ι (chooseG k) * (chooseB k : D.K_D) :=
    fun k => (D.hCosetSurj k).choose_spec.choose_spec
  let embFun : D.M_space → D.K_D → D.M_space :=
    fun x k => D.actB (chooseB k)⁻¹ (D.actΓD (chooseG k)⁻¹ x)
  have hEmbVal : ∀ (x : D.M_space) (g : D.Γ_D) (b : D.B),
      embFun x (D.ι g * (b : D.K_D)) = D.actB b⁻¹ (D.actΓD g⁻¹ x) := by
    intro x g b
    exact hWellDef (chooseG (D.ι g * (b : D.K_D))) g (chooseB (D.ι g * (b : D.K_D))) b x
      (hChooseEq (D.ι g * (b : D.K_D))).symm
  let emb : D.M_space →ₗ[ℂ] FrobIndSpace D.B D.actB :=
    { toFun := fun x =>
        ⟨embFun x, fun k b => by
          rw [hChooseEq k, mul_assoc]
          have h1 := hEmbVal x (chooseG k) (chooseB k * b)
          have h2 := hEmbVal x (chooseG k) (chooseB k)
          change embFun x (D.ι (chooseG k) * ((chooseB k * b : D.B) : D.K_D)) =
            D.actB b⁻¹ (embFun x (D.ι (chooseG k) * (chooseB k : D.K_D)))
          rw [h1, h2, mul_inv_rev, hActBMul]⟩
      map_add' := fun x y => by
        apply Subtype.ext; funext k
        simp [embFun, map_add]
      map_smul' := fun r x => by
        apply Subtype.ext; funext k
        simp [embFun, map_smul] }
  have hEmbInj : Function.Injective emb := by
    intro x y hxy
    have h1 := congrFun (congrArg Subtype.val hxy) (1 : D.K_D)
    have hOne : (1 : D.K_D) = D.ι 1 * ((1 : D.B) : D.K_D) := by simp
    change embFun x 1 = embFun y 1 at h1
    rw [hOne, hEmbVal, hEmbVal, inv_one, inv_one, D.hActΓDOne, D.hActΓDOne,
      hActBOne, hActBOne] at h1
    exact h1
  have hEmbEquivΓ : ∀ (g : D.Γ_D) (x : D.M_space),
      emb (D.actΓD g x) = frobIndAct D.B D.actB (D.ι g) (emb x) := by
    intro g x
    apply Subtype.ext; funext k
    rw [hChooseEq k]
    change embFun (D.actΓD g x) (D.ι (chooseG k) * (chooseB k : D.K_D)) =
      embFun x ((D.ι g)⁻¹ * (D.ι (chooseG k) * (chooseB k : D.K_D)))
    have hShift : (D.ι g)⁻¹ * (D.ι (chooseG k) * (chooseB k : D.K_D)) =
        D.ι (g⁻¹ * chooseG k) * (chooseB k : D.K_D) := by
      rw [map_mul, map_inv, mul_assoc]
    rw [hShift, hEmbVal, hEmbVal, mul_inv_rev, inv_inv, D.hActΓDMul]
  -- Step 4: Zariski density makes LinearMap.range emb K_D-stable -> construct actKD
  have hRangeInvΓ : ∀ g : D.Γ_D,
      (LinearMap.range emb).map (frobIndAct D.B D.actB (D.ι g)) ≤ LinearMap.range emb := by
    intro g
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨D.actΓD g x, hEmbEquivΓ g x⟩
  have hRangeInvKD : ∀ k : D.K_D,
      (LinearMap.range emb).map (frobIndAct D.B D.actB k) ≤ LinearMap.range emb :=
    hSubDense (LinearMap.range emb) hRangeInvΓ
  let embRangeEquiv : D.M_space ≃ₗ[ℂ] LinearMap.range emb :=
    LinearEquiv.ofInjective emb hEmbInj
  let actKD : D.K_D → (D.M_space →ₗ[ℂ] D.M_space) := fun k =>
    embRangeEquiv.symm.toLinearMap.comp <|
      ((frobIndAct D.B D.actB k).restrict (fun _ hy => hRangeInvKD k ⟨_, hy, rfl⟩)).comp
        embRangeEquiv.toLinearMap
  have hEmbEquivKD : ∀ (k : D.K_D) (x : D.M_space),
      emb (actKD k x) = frobIndAct D.B D.actB k (emb x) := by
    intro k x
    have h1 := congrArg Subtype.val (embRangeEquiv.apply_symm_apply
      ⟨frobIndAct D.B D.actB k (emb x), hRangeInvKD k ⟨emb x, ⟨x, rfl⟩, rfl⟩⟩)
    exact h1
  have hActKDOne : ∀ x : D.M_space, actKD 1 x = x := fun x => by
    apply hEmbInj
    rw [hEmbEquivKD 1 x]
    apply Subtype.ext; funext k; simp [frobIndAct]
  have hActKDMul : ∀ k₁ k₂ (x : D.M_space), actKD (k₁ * k₂) x = actKD k₁ (actKD k₂ x) := fun k₁ k₂ x => by
    apply hEmbInj
    rw [hEmbEquivKD (k₁ * k₂) x, hEmbEquivKD k₁, hEmbEquivKD k₂]
    apply Subtype.ext; funext k; simp [frobIndAct, mul_assoc]
  have hActKDExt : ∀ (g : D.Γ_D) (x : D.M_space), actKD (D.ι g) x = D.actΓD g x := fun g x => by
    apply hEmbInj
    rw [hEmbEquivKD (D.ι g) x, hEmbEquivΓ g x]
  -- Step 5: Complete reducibility of actKD and D.actΓD, and equality of fixed subspaces
  have hRedKD : IsCompletelyReducible actKD := by
    intro V hVInv
    let V_ind : Submodule ℂ (FrobIndSpace D.B D.actB) := V.map emb
    have hVIndInv : ∀ k : D.K_D, V_ind.map (frobIndAct D.B D.actB k) ≤ V_ind := by
      intro k
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨actKD k x, hVInv k ⟨x, hx, rfl⟩, hEmbEquivKD k x⟩
    obtain ⟨Z, hZInv, hComplZ⟩ := hRedInd V_ind hVIndInv
    let V' : Submodule ℂ D.M_space := Z.comap emb
    refine ⟨V', ?_, ?_⟩
    · intro k
      rintro _ ⟨x, hxZ, rfl⟩
      change emb (actKD k x) ∈ Z
      rw [hEmbEquivKD k x]
      exact hZInv k ⟨emb x, hxZ, rfl⟩
    · refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro x hxV hxV'
        have hx0 : emb x = 0 :=
          (Submodule.disjoint_def.mp hComplZ.disjoint) (emb x) ⟨x, hxV, rfl⟩ hxV'
        exact hEmbInj (hx0.trans (map_zero emb).symm)
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        have hmem : emb x ∈ V_ind ⊔ Z := by rw [hComplZ.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨v, hvV, rfl⟩, z, hzZ, hsum⟩
        have hz : z = emb (x - v) := by
          rw [map_sub]
          exact eq_sub_of_add_eq' hsum
        have hxv : x - v ∈ V' := by
          change emb (x - v) ∈ Z
          rw [← hz]; exact hzZ
        have hx : x = v + (x - v) := by abel
        rw [hx]
        exact Submodule.add_mem_sup hvV hxv
  have hRedΓD : IsCompletelyReducible D.actΓD := by
    intro V hVInv
    have hVInvKD : ∀ k : D.K_D, V.map (actKD k) ≤ V := by
      have hVIndInvΓ : ∀ g : D.Γ_D, (V.map emb).map (frobIndAct D.B D.actB (D.ι g)) ≤ V.map emb := by
        intro g
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨D.actΓD g x, hVInv g ⟨x, hx, rfl⟩, hEmbEquivΓ g x⟩
      have hVIndInvKD := hSubDense (V.map emb) hVIndInvΓ
      intro k
      rintro _ ⟨x, hx, rfl⟩
      have hmem : emb (actKD k x) ∈ V.map emb := by
        rw [hEmbEquivKD k x]
        exact hVIndInvKD k ⟨emb x, ⟨x, hx, rfl⟩, rfl⟩
      rcases hmem with ⟨y, hy, hyEq⟩
      rwa [← hEmbInj hyEq]
    obtain ⟨V', hV'InvKD, hCompl⟩ := hRedKD V hVInvKD
    refine ⟨V', fun g => ?_, hCompl⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [← hActKDExt g x]
    exact hV'InvKD (D.ι g) ⟨x, hx, rfl⟩
  have hFixedEq : linearFixedSubspace actKD = linearFixedSubspace D.actΓD := by
    ext x
    constructor
    · intro hx g
      rw [← hActKDExt g x]
      exact hx (D.ι g)
    · intro hx k
      apply hEmbInj
      rw [hEmbEquivKD k x]
      exact hVecDense (emb x) (fun g => by rw [← hEmbEquivΓ g x, hx g]) k
  have hActKDExtPow : ∀ (g : D.Γ_D) (j : ℕ), actKD (D.ι g ^ j) = D.actΓD (g ^ j) := by
    intro g j
    ext x
    rw [← map_pow]
    exact hActKDExt (g ^ j) x
  exact ⟨emb, actKD, hEmbInj, hActKDOne, hActKDMul, hActKDExt, hActKDExtPow, hEmbEquivKD,
    hEmbEquivΓ, hRedInd, hRedKD, hRedΓD, hFixedEq⟩

/-- Bridge B3 companion (Theorem 3.4 trace & odd-weight parity transfer):
for finite-dimensional `D.M_space` and any element `z_cent : D.K_D` (its central double-cover
interpretation is external), proves:
1. Every Frobenius power trace on `K_D` matches `D.actΓD`:
   `LinearMap.trace ℂ D.M_space (actKD (D.ι g ^ j)) = LinearMap.trace ℂ D.M_space (D.actΓD (g ^ j))`.
2. In odd weight `w`, if `z_cent` acts by `(-1 : ℂ)^w • id` on `actKD`, then both
   `linearFixedSubspace actKD = ⊥` and `linearFixedSubspace D.actΓD = ⊥`
   (hence `finrank = 0 = expectedInvDim w evenInvDim`). -/
theorem theorem_3_4_descent_trace_and_parity (D : FiniteExtensionDescentContext)
    [FiniteDimensional ℂ D.M_space]
    (hZariskiDense : ∀ (f : FrobIndSpace D.B D.actB) (φ : FrobIndSpace D.B D.actB →ₗ[ℂ] ℂ),
      (∀ g : D.Γ_D, φ (frobIndAct D.B D.actB (D.ι g) f) = φ f) →
      ∀ k : D.K_D, φ (frobIndAct D.B D.actB k f) = φ f)
    (w : ℤ) (z_cent : D.K_D) :
    ∃ (emb : D.M_space →ₗ[ℂ] FrobIndSpace D.B D.actB)
      (actKD : D.K_D → (D.M_space →ₗ[ℂ] D.M_space)),
      Function.Injective emb ∧
      (∀ k x, emb (actKD k x) = frobIndAct D.B D.actB k (emb x)) ∧
      IsCompletelyReducible (frobIndAct D.B D.actB) ∧
      IsCompletelyReducible actKD ∧
      IsCompletelyReducible D.actΓD ∧
      (∀ (g : D.Γ_D) (j : ℕ),
        LinearMap.trace ℂ D.M_space (actKD (D.ι g ^ j)) =
          LinearMap.trace ℂ D.M_space (D.actΓD (g ^ j))) ∧
      ((∀ x : D.M_space, actKD z_cent x = ((-1 : ℂ) ^ w) • x) → Odd w →
        linearFixedSubspace actKD = ⊥ ∧ linearFixedSubspace D.actΓD = ⊥ ∧
        Module.finrank ℂ (linearFixedSubspace actKD) = 0) := by
  obtain ⟨emb, actKD, hInj, _, _, _, hExtPow, hEquivKD, _, hRedInd, hRedKD, hRedΓD, hFixEq⟩ :=
    theorem_3_4_finite_extension_descent_bridge D hZariskiDense
  refine ⟨emb, actKD, hInj, hEquivKD, hRedInd, hRedKD, hRedΓD, ?_, ?_⟩
  · intro g j
    rw [hExtPow g j]
  · intro hCent hOdd
    have hNeg1 : (-1 : ℂ) ^ w = -1 := by
      rcases hOdd with ⟨m, rfl⟩
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, zpow_two]
      norm_num
    have hBotKD : linearFixedSubspace actKD = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have h1 : actKD z_cent x = x := hx z_cent
      have h2 : actKD z_cent x = -x := by rw [hCent x, hNeg1, neg_one_smul]
      have h3 : x + x = 0 := by
        have hEq : x = -x := h1.symm.trans h2
        calc x + x = x + -x := by conv_rhs => rw [← hEq]
          _ = 0 := add_neg_cancel x
      have h4 : (2 : ℂ) • x = 0 := by
        rw [two_smul]; exact h3
      exact (smul_eq_zero.mp h4).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
    refine ⟨hBotKD, hFixEq.symm.trans hBotKD, ?_⟩
    rw [hBotKD, finrank_bot]

end RMSatoTate.Proofs
