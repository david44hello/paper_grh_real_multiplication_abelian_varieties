-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import RMSatoTate.Defs.Bridges
public import RMSatoTate.Defs.Core
public import RMSatoTate.Proofs.Section3JointTate

/-!
# Section 3 Arithmetic Bridges (Lemmas 3.1 and 3.2)

1. **Bridge A1 (`lemma_3_1_hodge_plane_classification_bridge_proof`):**
   From `H : HodgeRMPlaneContext` (2D `E`-plane `V = E^2`, `E`-centralizer `D = rmCommSubalgebra H.ρ`,
   and `c`-swapped Hodge decomposition `V_σ = V^{1,0}_σ ⊕ V^{0,1}_σ` at EVERY real embedding
   `σ : E →+* ℝ`), proves:
   - Complex conjugation gives the `(0,1)`-eigenvalue `star (hodgeEig σ x)` automatically from
     real entries.
   - Every nonzero `x ∈ D` has `det x ≠ 0` (Hodge symmetry excludes rank 1, including split
     `E × E` projections), is invertible inside `D` via 2×2 Cayley–Hamilton, and `D` is
     commutative (hence a field).
   - `x ↦ x *ᵥ ![1, 0]` is an `E`-linear injection `D ↪ E^2`, proving `1 ≤ dim_E D ≤ 2`.
   - `dim_E D = 1 ↔ H.IsAbsIrredAtAllEmb` (using scalar-extension of the `sl_2`-commutant system
     `Cent_ℂ(σ) = ℂ · I_2` + reductivity for `→`, and distinct-eigenvalue eigenspace preservation
     for `←`).
   - `dim_E D = 2 ↔ H.IsTotallyImagCMWithCommonSign` (constructing `δ ∈ D \ E · 1` with `tr δ = 0`,
     `δ² = d₀` with `σ d₀ = -σ(det δ) < 0` at ALL real embeddings `σ : E →+* ℝ`, and ONE common
     Galois sign homomorphism `ε : Γ_F →* ℤˣ` acting as `id`/`star` on `hodgeEig σ` at ALL `σ`).
   - Given `factor`, its dimension match `hDimEq`, the predicate `isStronglyIrredSL2`, and
     `hConnectedReductiveSL2` identifying it with `H.IsAbsIrredAtAllEmb`, constructs
     `RMPlaneDichotomyInput` and establishes the dichotomy.

2. **Bridge A2 (`lemma_3_2_trace_square_density_bridge_proof`):**
   - Proves `(sl2TraceWitness t).det = 1` and `(sl2TraceWitness t).trace = t`.
   - Proves projective-link trace-square invariance `(tr (ε • (u g u⁻¹)))^2 = (tr g)^2` on BOTH
     `±` components (including `(I, -I)`).
   - Uses conjugation-invariant polynomial-vanishing implications on `SL_2(ℂ)` and `hFiniteGroup`
     to exclude matching `.finiteGroup` labels (`cls i ≠ .finiteGroup`).
   - Uses separately conjugation-invariant polynomial-vanishing implications on `SL_2(ℂ) × SL_2(ℂ)`
     to separate distinct indices `i ≠ j` in both matrix families (while squared traces agree for
     the same index via `hMeasAlgTraceSq`), ruling out `IsProjectiveLinkSet` between distinct indices.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace RMSatoTate.Proofs

open RMSatoTate.Defs

/-! ### Bridge A1: Lemma 3.1 Hodge Plane Classification -/

private lemma rmMatExt_injective {E : Type*} [Field E] (σ : E →+* ℝ) :
    Function.Injective (rmMatExt σ) := by
  intro A B hAB
  ext i j
  have h1 : (Complex.ofRealHom.comp σ) (A i j) = (Complex.ofRealHom.comp σ) (B i j) := by
    have := congrFun (congrFun hAB i) j
    simpa [rmMatExt, Matrix.map_apply] using this
  exact (Complex.ofRealHom.comp σ).injective h1

private lemma rmMatExt_mul {E : Type*} [Field E] (σ : E →+* ℝ)
    (A B : Matrix (Fin 2) (Fin 2) E) :
    rmMatExt σ (A * B) = rmMatExt σ A * rmMatExt σ B := by
  ext i j
  simp [rmMatExt, Matrix.map_apply, Matrix.mul_apply, map_mul]

private lemma rmMatExt_add {E : Type*} [Field E] (σ : E →+* ℝ)
    (A B : Matrix (Fin 2) (Fin 2) E) :
    rmMatExt σ (A + B) = rmMatExt σ A + rmMatExt σ B := by
  ext i j
  simp [rmMatExt, Matrix.map_apply]

private lemma rmMatExt_smul {E : Type*} [Field E] (σ : E →+* ℝ)
    (a : E) (A : Matrix (Fin 2) (Fin 2) E) :
    rmMatExt σ (a • A) = (Complex.ofReal (σ a)) • rmMatExt σ A := by
  ext i j
  simp [rmMatExt, Matrix.map_apply]

private lemma rmMatExt_one {E : Type*} [Field E] (σ : E →+* ℝ) :
    rmMatExt σ (1 : Matrix (Fin 2) (Fin 2) E) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rmMatExt, Matrix.map_apply]

private lemma rmMatExt_det {E : Type*} [Field E] (σ : E →+* ℝ)
    (A : Matrix (Fin 2) (Fin 2) E) :
    (rmMatExt σ A).det = Complex.ofReal (σ A.det) := by
  simp [rmMatExt, Matrix.det_fin_two, Matrix.map_apply]

private lemma rmMatExt_real_entries {E : Type*} [Field E] (σ : E →+* ℝ)
    (A : Matrix (Fin 2) (Fin 2) E) (i j : Fin 2) :
    star (rmMatExt σ A i j) = rmMatExt σ A i j := by
  simp [rmMatExt, Matrix.map_apply]

private lemma rmMatExt_mulVec_star {E : Type*} [Field E] (σ : E →+* ℝ)
    (A : Matrix (Fin 2) (Fin 2) E) (v : Fin 2 → ℂ) :
    rmMatExt σ A *ᵥ star v = star (rmMatExt σ A *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rmMatExt_real_entries, mul_comm]

private lemma hodgeEig_spec (H : HodgeRMPlaneContext) (σ : H.E →+* ℝ)
    (x : rmCommSubalgebra H.ρ) :
    rmMatExt σ x.1 *ᵥ H.hodgeVec σ = H.hodgeEig σ x • H.hodgeVec σ :=
  Classical.choose_spec (H.hCommPreservesHodge σ x.1 x.2)

private lemma hodgeEig_star_spec (H : HodgeRMPlaneContext) (σ : H.E →+* ℝ)
    (x : rmCommSubalgebra H.ρ) :
    rmMatExt σ x.1 *ᵥ star (H.hodgeVec σ) = star (H.hodgeEig σ x) • star (H.hodgeVec σ) := by
  rw [rmMatExt_mulVec_star, hodgeEig_spec]
  ext i
  simp [Pi.star_apply, Pi.smul_apply]

/-- Any `2 × 2` matrix over `ℂ` agreeing on the linearly independent pair
`![H.hodgeVec σ, star (H.hodgeVec σ)]` is uniquely determined. -/
private lemma mat_eq_of_hodgeBasis (H : HodgeRMPlaneContext) (σ : H.E →+* ℝ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (h0 : A *ᵥ H.hodgeVec σ = B *ᵥ H.hodgeVec σ)
    (h1 : A *ᵥ star (H.hodgeVec σ) = B *ᵥ star (H.hodgeVec σ)) :
    A = B := by
  have hSpan : Submodule.span ℂ (Set.range ![H.hodgeVec σ, star (H.hodgeVec σ)]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card (H.hHodgeSplit σ)]
    simp
  have hAll : ∀ v : Fin 2 → ℂ, A *ᵥ v = B *ᵥ v := by
    intro v
    have hv : v ∈ Submodule.span ℂ (Set.range ![H.hodgeVec σ, star (H.hodgeVec σ)]) := by
      rw [hSpan]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨k, rfl⟩
      fin_cases k
      · simpa using h0
      · simpa using h1
    · simp
    · intro x y _ _ hx hy
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hx, hy]
    · intro c x _ hx
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hx]
  ext i j
  have := congrFun (hAll (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

private lemma hodgeBasis_det_ne_zero (H : HodgeRMPlaneContext) (σ : H.E →+* ℝ) :
    (Matrix.of ![H.hodgeVec σ, star (H.hodgeVec σ)]).det ≠ 0 := by
  intro hDet
  have hDetT : (Matrix.of ![H.hodgeVec σ, star (H.hodgeVec σ)])ᵀ.det = 0 := by
    rw [Matrix.det_transpose]
    exact hDet
  have hDep := Matrix.exists_mulVec_eq_zero_iff.mpr hDetT
  rcases hDep with ⟨c, hcNe, hcMul⟩
  have hLin : ∑ i : Fin 2, c i • ![H.hodgeVec σ, star (H.hodgeVec σ)] i = 0 := by
    ext j
    have := congrFun hcMul j
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using this
  have hZero := Fintype.linearIndependent_iff.mp (H.hHodgeSplit σ) c hLin
  exact hcNe (funext hZero)

private lemma hodgeEig_det_eq_normSq (H : HodgeRMPlaneContext) (σ : H.E →+* ℝ)
    (x : rmCommSubalgebra H.ρ) :
    Complex.ofReal (σ x.1.det) = ((Complex.normSq (H.hodgeEig σ x) : ℝ) : ℂ) := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := (Matrix.of ![H.hodgeVec σ, star (H.hodgeVec σ)])ᵀ
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![H.hodgeEig σ x, star (H.hodgeEig σ x)]
  have hConj : rmMatExt σ x.1 * P = P * D := by
    ext i j
    fin_cases j
    · have h0 := congrFun (hodgeEig_spec H σ x) i
      simpa [P, D, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using h0
    · have h1 := congrFun (hodgeEig_star_spec H σ x) i
      simpa [P, D, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using h1
  have hDetEq : (rmMatExt σ x.1).det * P.det = P.det * D.det := by
    calc
      (rmMatExt σ x.1).det * P.det = (rmMatExt σ x.1 * P).det := (Matrix.det_mul _ _).symm
      _ = (P * D).det := by rw [hConj]
      _ = P.det * D.det := Matrix.det_mul _ _
  have hPDet : P.det ≠ 0 := by
    simpa [P, Matrix.det_transpose] using hodgeBasis_det_ne_zero H σ
  have hDet : (rmMatExt σ x.1).det = D.det :=
    mul_right_cancel₀ hPDet (by simpa [mul_comm] using hDetEq)
  rw [← rmMatExt_det σ x.1, hDet]
  simp [D, Matrix.det_diagonal, Fin.prod_univ_two, Complex.mul_conj]

private lemma hodgeEig_injective (H : HodgeRMPlaneContext) (σ : H.E →+* ℝ) :
    Function.Injective (H.hodgeEig σ) := by
  intro x y hxy
  apply Subtype.ext
  apply rmMatExt_injective σ
  apply mat_eq_of_hodgeBasis H σ
  · rw [hodgeEig_spec, hodgeEig_spec, hxy]
  · rw [hodgeEig_star_spec, hodgeEig_star_spec, hxy]

private lemma hodgeEig_zero (H : HodgeRMPlaneContext) (σ : H.E →+* ℝ) :
    H.hodgeEig σ 0 = 0 := by
  have h0 := hodgeEig_spec H σ 0
  have hMap0 : rmMatExt σ (0 : Matrix (Fin 2) (Fin 2) H.E) = 0 := by
    ext i j; simp [rmMatExt]
  rw [show (0 : rmCommSubalgebra H.ρ).1 = 0 from rfl, hMap0, Matrix.zero_mulVec] at h0
  have hvNe : H.hodgeVec σ ≠ 0 := by
    intro hv
    have := (H.hHodgeSplit σ).ne_zero (0 : Fin 2)
    exact this (by simpa using hv)
  rcases smul_eq_zero.mp h0.symm with h | h
  · exact h
  · exact absurd h hvNe

private lemma hodgeEig_one (H : HodgeRMPlaneContext) (σ : H.E →+* ℝ) :
    H.hodgeEig σ 1 = 1 := by
  have h1 := hodgeEig_spec H σ 1
  rw [show (1 : rmCommSubalgebra H.ρ).1 = 1 from rfl, rmMatExt_one, Matrix.one_mulVec] at h1
  have hvNe : H.hodgeVec σ ≠ 0 := by
    intro hv
    have := (H.hHodgeSplit σ).ne_zero (0 : Fin 2)
    exact this (by simpa using hv)
  have hSub : (H.hodgeEig σ 1 - 1) • H.hodgeVec σ = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  rcases smul_eq_zero.mp hSub with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hvNe

private lemma hodgeEig_add (H : HodgeRMPlaneContext) (σ : H.E →+* ℝ)
    (x y : rmCommSubalgebra H.ρ) :
    H.hodgeEig σ (x + y) = H.hodgeEig σ x + H.hodgeEig σ y := by
  have hvNe : H.hodgeVec σ ≠ 0 := by
    intro hv
    exact (H.hHodgeSplit σ).ne_zero (0 : Fin 2) (by simpa using hv)
  have hEq : H.hodgeEig σ (x + y) • H.hodgeVec σ =
      (H.hodgeEig σ x + H.hodgeEig σ y) • H.hodgeVec σ := by
    rw [← hodgeEig_spec, show (x + y).1 = x.1 + y.1 from rfl, rmMatExt_add, Matrix.add_mulVec,
      hodgeEig_spec, hodgeEig_spec, add_smul]
  have hSub : (H.hodgeEig σ (x + y) - (H.hodgeEig σ x + H.hodgeEig σ y)) • H.hodgeVec σ = 0 := by
    rw [sub_smul, hEq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hSub).resolve_right hvNe)

private lemma hodgeEig_mul (H : HodgeRMPlaneContext) (σ : H.E →+* ℝ)
    (x y : rmCommSubalgebra H.ρ) :
    H.hodgeEig σ (x * y) = H.hodgeEig σ x * H.hodgeEig σ y := by
  have hvNe : H.hodgeVec σ ≠ 0 := by
    intro hv
    exact (H.hHodgeSplit σ).ne_zero (0 : Fin 2) (by simpa using hv)
  have hEq : H.hodgeEig σ (x * y) • H.hodgeVec σ =
      (H.hodgeEig σ x * H.hodgeEig σ y) • H.hodgeVec σ := by
    rw [← hodgeEig_spec, show (x * y).1 = x.1 * y.1 from rfl, rmMatExt_mul, ← Matrix.mulVec_mulVec,
      hodgeEig_spec, Matrix.mulVec_smul, hodgeEig_spec, smul_smul, mul_comm]
  have hSub : (H.hodgeEig σ (x * y) - H.hodgeEig σ x * H.hodgeEig σ y) • H.hodgeVec σ = 0 := by
    rw [sub_smul, hEq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hSub).resolve_right hvNe)

private lemma hodgeEig_algebraMap (H : HodgeRMPlaneContext) (σ : H.E →+* ℝ) (a : H.E) :
    H.hodgeEig σ (algebraMap H.E (rmCommSubalgebra H.ρ) a) = Complex.ofReal (σ a) := by
  have hvNe : H.hodgeVec σ ≠ 0 := by
    intro hv
    exact (H.hHodgeSplit σ).ne_zero (0 : Fin 2) (by simpa using hv)
  have hEq : H.hodgeEig σ (algebraMap H.E (rmCommSubalgebra H.ρ) a) • H.hodgeVec σ =
      Complex.ofReal (σ a) • H.hodgeVec σ := by
    rw [← hodgeEig_spec]
    have hVal : (algebraMap H.E (rmCommSubalgebra H.ρ) a).1 =
        a • (1 : Matrix (Fin 2) (Fin 2) H.E) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [hVal, rmMatExt_smul, rmMatExt_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hSub : (H.hodgeEig σ (algebraMap H.E (rmCommSubalgebra H.ρ) a) -
      Complex.ofReal (σ a)) • H.hodgeVec σ = 0 := by
    rw [sub_smul, hEq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hSub).resolve_right hvNe)

/-- Every nonzero element of the centralizer `D = rmCommSubalgebra H.ρ` has nonzero determinant
(Hodge symmetry rules out rank-1 elements such as `E × E` coordinate projections). -/
private lemma rmComm_det_ne_zero (H : HodgeRMPlaneContext)
    (x : rmCommSubalgebra H.ρ) (hx : x ≠ 0) : x.1.det ≠ 0 := by
  obtain ⟨σ⟩ := H.hRealEmb
  have hEigNe : H.hodgeEig σ x ≠ 0 := by
    intro h0
    exact hx (hodgeEig_injective H σ (h0.trans (hodgeEig_zero H σ).symm))
  have hNormPos : 0 < Complex.normSq (H.hodgeEig σ x) := Complex.normSq_pos.mpr hEigNe
  have hDetC := hodgeEig_det_eq_normSq H σ x
  have hDetReal : σ x.1.det = Complex.normSq (H.hodgeEig σ x) := Complex.ofReal_injective hDetC
  intro hDetZero
  rw [hDetZero, map_zero] at hDetReal
  linarith

/-- For every nonzero `x ∈ D` and EVERY real embedding `σ`, `σ (det x) > 0`. -/
private lemma rmComm_sigma_det_pos (H : HodgeRMPlaneContext) (σ : H.E →+* ℝ)
    (x : rmCommSubalgebra H.ρ) (hx : x ≠ 0) : 0 < σ x.1.det := by
  have hEigNe : H.hodgeEig σ x ≠ 0 := by
    intro h0
    exact hx (hodgeEig_injective H σ (h0.trans (hodgeEig_zero H σ).symm))
  have hDetReal : σ x.1.det = Complex.normSq (H.hodgeEig σ x) :=
    Complex.ofReal_injective (hodgeEig_det_eq_normSq H σ x)
  rw [hDetReal]
  exact Complex.normSq_pos.mpr hEigNe

/-- 2×2 Cayley–Hamilton identity in `M_2(E)`. -/
private lemma cayley_hamilton_fin2 {E : Type*} [CommRing E] (A : Matrix (Fin 2) (Fin 2) E) :
    A * A - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) E) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

/-- The centralizer `D = rmCommSubalgebra H.ρ` is commutative and every nonzero element has a
multiplicative inverse inside `D`. -/
private lemma rmComm_comm_and_inv (H : HodgeRMPlaneContext) :
    (∀ x y : rmCommSubalgebra H.ρ, x * y = y * x) ∧
    (∀ x : rmCommSubalgebra H.ρ, x ≠ 0 → ∃ y : rmCommSubalgebra H.ρ, x * y = 1 ∧ y * x = 1) := by
  obtain ⟨σ⟩ := H.hRealEmb
  refine ⟨fun x y => ?_, fun x hx => ?_⟩
  · apply hodgeEig_injective H σ
    rw [hodgeEig_mul, hodgeEig_mul, mul_comm]
  · have hDet : x.1.det ≠ 0 := rmComm_det_ne_zero H x hx
    let y : rmCommSubalgebra H.ρ :=
      (x.1.det)⁻¹ • (algebraMap H.E (rmCommSubalgebra H.ρ) x.1.trace - x)
    have hCH := cayley_hamilton_fin2 x.1
    have hProd : x.1 * y.1 = 1 := by
      have hyVal : y.1 = (x.1.det)⁻¹ • (x.1.trace • (1 : Matrix (Fin 2) (Fin 2) H.E) - x.1) := by
        simp only [y, Subalgebra.coe_smul, Subalgebra.coe_sub, Algebra.algebraMap_eq_smul_one,
          Subalgebra.coe_one]
      rw [hyVal, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      have hEq : x.1.trace • x.1 - x.1 * x.1 = x.1.det • (1 : Matrix (Fin 2) (Fin 2) H.E) := by
        have h1 : x.1 * x.1 - x.1.trace • x.1 = -(x.1.det • (1 : Matrix (Fin 2) (Fin 2) H.E)) :=
          eq_neg_of_add_eq_zero_left hCH
        simpa [neg_sub] using congrArg Neg.neg h1
      rw [hEq, smul_smul, inv_mul_cancel₀ hDet, one_smul]
    have hComm : y * x = x * y := by
      apply hodgeEig_injective H σ
      rw [hodgeEig_mul, hodgeEig_mul, mul_comm]
    exact ⟨y, Subtype.ext hProd, hComm.trans (Subtype.ext hProd)⟩

/-- `1 ≤ dim_E D ≤ 2`, proved by the `E`-linear evaluation injection `x ↦ x *ᵥ ![1, 0] : D ↪ E^2`. -/
private lemma rmComm_finrank_bounds (H : HodgeRMPlaneContext) :
    1 ≤ Module.finrank H.E (rmCommSubalgebra H.ρ) ∧
    Module.finrank H.E (rmCommSubalgebra H.ρ) ≤ 2 := by
  let v₀ : Fin 2 → H.E := ![1, 0]
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [v₀] at this
  let ev : rmCommSubalgebra H.ρ →ₗ[H.E] (Fin 2 → H.E) :=
    { toFun := fun x => x.1 *ᵥ v₀
      map_add' := fun x y => Matrix.add_mulVec x.1 y.1 v₀
      map_smul' := fun a x => by simp [Matrix.smul_mulVec] }
  have hEvInj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hxNe
    obtain ⟨y, _, hyx⟩ := (rmComm_comm_and_inv H).2 x hxNe
    have h0 : v₀ = 0 := by
      calc
        v₀ = (1 : Matrix (Fin 2) (Fin 2) H.E) *ᵥ v₀ := (Matrix.one_mulVec v₀).symm
        _ = (y.1 * x.1) *ᵥ v₀ := by rw [show y.1 * x.1 = 1 from congrArg Subtype.val hyx]
        _ = y.1 *ᵥ (x.1 *ᵥ v₀) := (Matrix.mulVec_mulVec v₀ y.1 x.1).symm
        _ = y.1 *ᵥ 0 := by rw [show x.1 *ᵥ v₀ = 0 from hx]
        _ = 0 := Matrix.mulVec_zero _
    exact hv₀ h0
  have hLe : Module.finrank H.E (rmCommSubalgebra H.ρ) ≤ 2 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hEvInj
    simpa [Module.finrank_fin_fun] using h1
  have hPos : 0 < Module.finrank H.E (rmCommSubalgebra H.ρ) := by
    have : Nontrivial (rmCommSubalgebra H.ρ) := ⟨⟨1, 0, by
      intro h
      have := congrFun (congrFun (congrArg Subtype.val h) 0) 0
      simp at this⟩⟩
    exact Module.finrank_pos
  exact ⟨hPos, hLe⟩

/-- Scalar-extension of trivial `E`-centralizer: if `dim_E (rmCommSubalgebra H.ρ) = 1`, then for
every real embedding `σ`, every `M ∈ M_2(ℂ)` commuting with all `rmMatExt σ (H.ρ g)` is a
scalar multiple of `1`. -/
private lemma rmComm_dim1_scalar_ext (H : HodgeRMPlaneContext)
    (hDim1 : Module.finrank H.E (rmCommSubalgebra H.ρ) = 1)
    (σ : H.E →+* ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ g : H.Γ_geom, M * rmMatExt σ (H.ρ g) = rmMatExt σ (H.ρ g) * M) :
    ∃ c : ℂ, M = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨σ₀⟩ := H.hRealEmb
  have h2Ne : (2 : H.E) ≠ 0 := by
    intro h2
    have h2R : σ₀ (2 : H.E) = σ₀ 0 := congrArg σ₀ h2
    rw [map_ofNat, map_zero] at h2R
    norm_num at h2R
  -- Express any `2 × 2` matrix over `E` in the `sl_2(E)` basis `B₀, B₁, B₂` modulo `I_2`.
  let B : Fin 3 → Matrix (Fin 2) (Fin 2) H.E :=
    ![!![1, 0; 0, -1], !![0, 1; 0, 0], !![0, 0; 1, 0]]
  let row : H.Γ_geom × Fin 2 × Fin 2 → (Fin 3 → H.E) :=
    fun p k => (B k * H.ρ p.1 - H.ρ p.1 * B k) p.2.1 p.2.2
  let W : Submodule H.E (Fin 3 → H.E) := Submodule.span H.E (Set.range row)
  have hWTop : W = ⊤ := by
    by_contra hWNe
    have hLt : Module.finrank H.E W < Module.finrank H.E (Fin 3 → H.E) :=
      Submodule.finrank_lt hWNe
    -- Construct a nonzero vector `v : Fin 3 → H.E` orthogonal to all rows in `W`.
    let evalMap : (Fin 3 → H.E) →ₗ[H.E] Module.Dual H.E W :=
      { toFun := fun v =>
          { toFun := fun w => dotProduct w.1 v
            map_add' := fun u w => by simp [add_dotProduct]
            map_smul' := fun a w => by simp [smul_dotProduct] }
        map_add' := fun u v => by ext w; simp [dotProduct_add]
        map_smul' := fun a v => by ext w; simp [dotProduct_smul] }
    have hDualLe : Module.finrank H.E (Module.Dual H.E W) = Module.finrank H.E W :=
      Subspace.dual_finrank_eq
    have hKerPos : 0 < Module.finrank H.E (LinearMap.ker evalMap) := by
      have hRN := LinearMap.finrank_range_add_finrank_ker evalMap
      have hRanLe : Module.finrank H.E (LinearMap.range evalMap) ≤
          Module.finrank H.E (Module.Dual H.E W) := Submodule.finrank_le _
      omega
    have hKerNeBot : LinearMap.ker evalMap ≠ ⊥ := by
      intro hBot
      rw [hBot, finrank_bot] at hKerPos
      omega
    obtain ⟨v, hvKer, hvNe0⟩ : ∃ v : Fin 3 → H.E, v ∈ LinearMap.ker evalMap ∧ v ≠ 0 := by
      by_contra hAll
      push Not at hAll
      exact hKerNeBot (by
        ext x
        simp only [Submodule.mem_bot]
        exact ⟨hAll x, fun hx => hx ▸ Submodule.zero_mem _⟩)
    let N : Matrix (Fin 2) (Fin 2) H.E := ∑ k : Fin 3, v k • B k
    have hNComm : N ∈ rmCommSubalgebra H.ρ := by
      intro g
      apply sub_eq_zero.mp
      ext i j
      have hRowMem : row (g, i, j) ∈ W := Submodule.subset_span ⟨(g, i, j), rfl⟩
      have hDot0 : dotProduct (row (g, i, j)) v = 0 := by
        have h := LinearMap.mem_ker.mp hvKer
        exact congrFun (congrArg DFunLike.coe h) ⟨row (g, i, j), hRowMem⟩
      have hExp : (N * H.ρ g - H.ρ g * N) i j = dotProduct (row (g, i, j)) v := by
        simp only [N, row, dotProduct, Finset.sum_mul, Finset.mul_sum, Matrix.sub_apply,
          Matrix.sum_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
      rw [hExp, hDot0]
      rfl
    -- Since `dim_E D = 1`, `N` is a scalar multiple of `1`; but `tr N = 0`, so `N = 0` and `v = 0`!
    have hSubEq : (⊤ : Submodule H.E (rmCommSubalgebra H.ρ)) =
        Submodule.span H.E {(1 : rmCommSubalgebra H.ρ)} := by
      symm
      apply Submodule.eq_top_of_finrank_eq
      have h1Ne : (1 : rmCommSubalgebra H.ρ) ≠ 0 := by
        intro h
        have := congrFun (congrFun (congrArg Subtype.val h) 0) 0
        simp at this
      rw [finrank_span_singleton h1Ne, hDim1]
    have hNMem : (⟨N, hNComm⟩ : rmCommSubalgebra H.ρ) ∈
        Submodule.span H.E {(1 : rmCommSubalgebra H.ρ)} := by
      rw [← hSubEq]; trivial
    rcases Submodule.mem_span_singleton.mp hNMem with ⟨a, ha⟩
    have hNEq : N = a • (1 : Matrix (Fin 2) (Fin 2) H.E) :=
      (congrArg Subtype.val ha).symm
    have hTrN : N.trace = 0 := by
      simp [N, B, Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two]
    have hTrA : (a • (1 : Matrix (Fin 2) (Fin 2) H.E)).trace = 2 * a := by
      simp [Matrix.trace, two_mul]
    have ha0 : a = 0 := by
      have : 2 * a = 0 := by rw [← hTrA, ← hNEq, hTrN]
      exact (mul_eq_zero.mp this).resolve_left h2Ne
    rw [ha0, zero_smul] at hNEq
    have hv0 : v = 0 := by
      ext k
      fin_cases k
      · have := congrFun (congrFun hNEq 0) 0
        simpa [N, B, Fin.sum_univ_three] using this
      · have := congrFun (congrFun hNEq 0) 1
        simpa [N, B, Fin.sum_univ_three] using this
      · have := congrFun (congrFun hNEq 1) 0
        simpa [N, B, Fin.sum_univ_three] using this
    exact hvNe0 hv0
  -- Now write `M = (tr M / 2) • 1 + ∑ k, w k • (rmMatExt σ (B k))` over `ℂ`.
  let w : Fin 3 → ℂ := ![(M 0 0 - M 1 1) / 2, M 0 1, M 1 0]
  have hMDecomp : M = (M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ∑ k : Fin 3, w k • rmMatExt σ (B k) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [w, B, rmMatExt, Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring
  have hRowDot : ∀ p : H.Γ_geom × Fin 2 × Fin 2,
      dotProduct (fun k => Complex.ofReal (σ (row p k))) w = 0 := by
    intro ⟨g, i, j⟩
    have hCommW : (∑ k : Fin 3, w k • rmMatExt σ (B k)) * rmMatExt σ (H.ρ g) -
        rmMatExt σ (H.ρ g) * (∑ k : Fin 3, w k • rmMatExt σ (B k)) = 0 := by
      have h1 : M * rmMatExt σ (H.ρ g) - rmMatExt σ (H.ρ g) * M = 0 := sub_eq_zero.mpr (hM g)
      rw [hMDecomp, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one] at h1
      simpa [add_sub_add_left_eq_sub] using h1
    have hEntry := congrFun (congrFun hCommW i) j
    have hMapRow : ∀ k : Fin 3,
        Complex.ofReal (σ (row (g, i, j) k)) =
          (rmMatExt σ (B k) * rmMatExt σ (H.ρ g) - rmMatExt σ (H.ρ g) * rmMatExt σ (B k)) i j := by
      intro k
      have : rmMatExt σ (B k * H.ρ g - H.ρ g * B k) =
          rmMatExt σ (B k) * rmMatExt σ (H.ρ g) - rmMatExt σ (H.ρ g) * rmMatExt σ (B k) := by
        ext a b; simp [rmMatExt, Matrix.map_apply, Matrix.mul_apply, map_sub, map_mul]
      have h2 := congrFun (congrFun this i) j
      simpa [row, rmMatExt, Matrix.map_apply] using h2
    have hSumEq : dotProduct (fun k => Complex.ofReal (σ (row (g, i, j) k))) w =
        ((∑ k : Fin 3, w k • rmMatExt σ (B k)) * rmMatExt σ (H.ρ g) -
          rmMatExt σ (H.ρ g) * (∑ k : Fin 3, w k • rmMatExt σ (B k))) i j := by
      simp only [dotProduct, hMapRow, Finset.sum_mul, Finset.mul_sum, Matrix.sub_apply,
        Matrix.sum_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
    rw [hSumEq, hEntry]
    rfl
  -- Every vector `u ∈ W` satisfies `dotProduct (ofReal ∘ σ ∘ u) w = 0`.
  have hAllW : ∀ u ∈ W, dotProduct (fun k => Complex.ofReal (σ (u k))) w = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨p, rfl⟩
      exact hRowDot p
    · simp [dotProduct]
    · intro x y _ _ hx hy
      have : dotProduct (fun k => Complex.ofReal (σ ((x + y) k))) w =
          dotProduct (fun k => Complex.ofReal (σ (x k))) w +
          dotProduct (fun k => Complex.ofReal (σ (y k))) w := by
        simp [dotProduct, Finset.sum_add_distrib, add_mul]
      rw [this, hx, hy, add_zero]
    · intro a x _ hx
      have : dotProduct (fun k => Complex.ofReal (σ ((a • x) k))) w =
          Complex.ofReal (σ a) * dotProduct (fun k => Complex.ofReal (σ (x k))) w := by
        simp [dotProduct, Finset.mul_sum, mul_assoc]
      rw [this, hx, mul_zero]
  have hw0 : ∀ k : Fin 3, w k = 0 := by
    intro k
    let ek : Fin 3 → H.E := Pi.single k (1 : H.E)
    have hMem : ek ∈ W := by rw [hWTop]; trivial
    have hDot := hAllW ek hMem
    have hSingle : dotProduct (fun j => Complex.ofReal (σ (ek j))) w = w k := by
      simp only [dotProduct, ek, Fin.sum_univ_three]
      fin_cases k <;> simp
    rw [← hSingle, hDot]
  refine ⟨M.trace / 2, ?_⟩
  conv_lhs => rw [hMDecomp]
  have hSum0 : ∑ k : Fin 3, w k • rmMatExt σ (B k) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hw0 k, zero_smul]
  rw [hSum0, add_zero]

/-- `dim_E D = 2 → H.IsTotallyImagCMWithCommonSign`, constructing `δ ∈ D \ E · 1` with `tr δ = 0`,
`δ² = d₀` (`σ d₀ < 0` at EVERY real embedding `σ`), and ONE common Galois sign character
`ε : Γ_F →* ℤˣ`. -/
private lemma rmComm_dim2_implies_cm (H : HodgeRMPlaneContext)
    (hDim2 : Module.finrank H.E (rmCommSubalgebra H.ρ) = 2) :
    H.IsTotallyImagCMWithCommonSign := by
  obtain ⟨σ₀⟩ := H.hRealEmb
  have h2Ne : (2 : H.E) ≠ 0 := by
    intro h2
    have h2R : σ₀ (2 : H.E) = σ₀ 0 := congrArg σ₀ h2
    rw [map_ofNat, map_zero] at h2R
    norm_num at h2R
  -- Pick `α ∈ D` not in `E · 1`.
  have hSpanLt : Submodule.span H.E {(1 : rmCommSubalgebra H.ρ)} ≠ ⊤ := by
    intro hTop
    have h1Ne : (1 : rmCommSubalgebra H.ρ) ≠ 0 := by
      intro h
      have := congrFun (congrFun (congrArg Subtype.val h) 0) 0
      simp at this
    have hEq := congrArg (fun S : Submodule H.E (rmCommSubalgebra H.ρ) => Module.finrank H.E S) hTop
    rw [finrank_span_singleton h1Ne, finrank_top, hDim2] at hEq
    omega
  have hExists : ∃ α : rmCommSubalgebra H.ρ, α ∉ Submodule.span H.E {(1 : rmCommSubalgebra H.ρ)} := by
    by_contra hAll
    push Not at hAll
    exact hSpanLt (Submodule.eq_top_iff'.mpr hAll)
  rcases hExists with ⟨α, hα⟩
  -- Trace-free shift `δ := α - (tr α / 2) • 1`.
  let δ : rmCommSubalgebra H.ρ :=
    α - algebraMap H.E (rmCommSubalgebra H.ρ) (α.1.trace / 2)
  have hδNotSpan : δ ∉ Submodule.span H.E {(1 : rmCommSubalgebra H.ρ)} := by
    intro hMem
    rcases Submodule.mem_span_singleton.mp hMem with ⟨c, hc⟩
    apply hα
    refine Submodule.mem_span_singleton.mpr ⟨c + α.1.trace / 2, ?_⟩
    have hc' : δ = algebraMap H.E (rmCommSubalgebra H.ρ) c := by
      simpa [Algebra.algebraMap_eq_smul_one] using hc.symm
    have hαEq : α = δ + algebraMap H.E (rmCommSubalgebra H.ρ) (α.1.trace / 2) :=
      (sub_add_cancel _ _).symm
    conv_rhs => rw [hαEq, hc', ← map_add, Algebra.algebraMap_eq_smul_one]
  have hδNe : δ ≠ 0 := fun h0 => hδNotSpan (h0 ▸ Submodule.zero_mem _)
  have hδTr : δ.1.trace = 0 := by
    have hδVal : δ.1 = α.1 - (α.1.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) H.E) := by
      simp only [δ, Subalgebra.coe_sub, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul,
        Subalgebra.coe_one]
    rw [hδVal]
    simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have hTr1 : (1 : Matrix (Fin 2) (Fin 2) H.E).trace = 2 := by
      simp [Matrix.trace]
    rw [hTr1, div_mul_cancel₀ _ h2Ne, sub_self]
  let d₀ : H.E := -δ.1.det
  have hδSq : δ ^ 2 = algebraMap H.E (rmCommSubalgebra H.ρ) d₀ := by
    apply Subtype.ext
    have hCH := cayley_hamilton_fin2 δ.1
    rw [hδTr, zero_smul, sub_zero] at hCH
    have h1 : δ.1 * δ.1 = -(δ.1.det • (1 : Matrix (Fin 2) (Fin 2) H.E)) :=
      eq_neg_of_add_eq_zero_left hCH
    have hL : (δ ^ 2).1 = δ.1 * δ.1 := by rw [sq]; rfl
    have hR : (algebraMap H.E (rmCommSubalgebra H.ρ) d₀).1 =
        (-δ.1.det) • (1 : Matrix (Fin 2) (Fin 2) H.E) := by
      rw [Algebra.algebraMap_eq_smul_one]; rfl
    rw [hL, hR]
    simpa [neg_smul] using h1
  have hSigmaNeg : ∀ σ : H.E →+* ℝ, σ d₀ < 0 := by
    intro σ
    have hPos := rmComm_sigma_det_pos H σ δ hδNe
    simp [d₀, map_neg, hPos]
  -- `{1, δ}` is `E`-linearly independent and spans `D` (since `dim_E D = 2`).
  have hLinInd : LinearIndependent H.E ![(1 : rmCommSubalgebra H.ρ), δ] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hEq : c 0 • (1 : rmCommSubalgebra H.ρ) + c 1 • δ = 0 := by
      simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra hNe
      apply hδNotSpan
      refine Submodule.mem_span_singleton.mpr ⟨-(c 1)⁻¹ * c 0, ?_⟩
      have h1 : c 1 • δ = -(c 0 • (1 : rmCommSubalgebra H.ρ)) := eq_neg_of_add_eq_zero_right hEq
      calc
        (-(c 1)⁻¹ * c 0) • (1 : rmCommSubalgebra H.ρ)
            = (c 1)⁻¹ • (-(c 0 • (1 : rmCommSubalgebra H.ρ))) := by
              rw [smul_neg, ← neg_smul, smul_smul]
        _ = (c 1)⁻¹ • (c 1 • δ) := by rw [← h1]
        _ = δ := by rw [smul_smul, inv_mul_cancel₀ hNe, one_smul]
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero] at hEq
      have h1Ne : (1 : rmCommSubalgebra H.ρ) ≠ 0 := by
        intro h
        have := congrFun (congrFun (congrArg Subtype.val h) 0) 0
        simp at this
      exact (smul_eq_zero.mp hEq).resolve_right h1Ne
    intro i; fin_cases i <;> assumption
  have hSpanTop : Submodule.span H.E (Set.range ![(1 : rmCommSubalgebra H.ρ), δ]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hLinInd, hDim2]
    simp
  have hDecomp : ∀ x : rmCommSubalgebra H.ρ, ∃ a b : H.E,
      x = algebraMap H.E (rmCommSubalgebra H.ρ) a +
          algebraMap H.E (rmCommSubalgebra H.ρ) b * δ := by
    intro x
    have hRange : Set.range ![(1 : rmCommSubalgebra H.ρ), δ] = {(1 : rmCommSubalgebra H.ρ), δ} := by
      ext z; simp; tauto
    have hxMem : x ∈ Submodule.span H.E {(1 : rmCommSubalgebra H.ρ), δ} := by
      rw [← hRange, hSpanTop]; trivial
    rcases Submodule.mem_span_pair.mp hxMem with ⟨c₀, c₁, hc⟩
    refine ⟨c₀, c₁, ?_⟩
    rw [← hc, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  -- Galois action on `δ`: `(galAct g δ)^2 = δ^2`, so `galAct g δ = ±δ`.
  have hGalSign : ∀ g : H.Γ_F, H.galAct g δ = δ ∨ H.galAct g δ = -δ := by
    intro g
    have hSqEq : (H.galAct g δ) ^ 2 = δ ^ 2 := by
      calc
        (H.galAct g δ) ^ 2 = H.galAct g (δ ^ 2) := (map_pow (H.galAct g) δ 2).symm
        _ = H.galAct g (algebraMap H.E (rmCommSubalgebra H.ρ) d₀) := by rw [hδSq]
        _ = algebraMap H.E (rmCommSubalgebra H.ρ) d₀ := (H.galAct g).commutes d₀
        _ = δ ^ 2 := hδSq.symm
    have hEigSq : (H.hodgeEig σ₀ (H.galAct g δ)) ^ 2 = (H.hodgeEig σ₀ δ) ^ 2 := by
      rw [sq, sq, ← hodgeEig_mul, ← hodgeEig_mul]
      simpa [sq] using congrArg (H.hodgeEig σ₀) hSqEq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hEigSq with hPos | hNeg
    · exact Or.inl (hodgeEig_injective H σ₀ hPos)
    · refine Or.inr (hodgeEig_injective H σ₀ ?_)
      have hNegEig : H.hodgeEig σ₀ (-δ) = -H.hodgeEig σ₀ δ := by
        have h0 := hodgeEig_add H σ₀ (-δ) δ
        rw [neg_add_cancel, hodgeEig_zero] at h0
        exact eq_neg_of_add_eq_zero_left h0.symm
      rw [hNegEig, hNeg]
  classical
  let εFun : H.Γ_F → ℤˣ := fun g => if H.galAct g δ = δ then 1 else -1
  have hGalActδ : ∀ g : H.Γ_F, H.galAct g δ = if εFun g = 1 then δ else -δ := by
    intro g
    by_cases h : H.galAct g δ = δ
    · simp [εFun, h]
    · have hNeg := (hGalSign g).resolve_left h
      have hNe : (-1 : ℤˣ) ≠ 1 := by decide
      simp [εFun, hNe, hNeg]
  have hNegδNe : -δ ≠ δ := by
    intro hEq
    have h2δ : (2 : H.E) • δ = 0 := by
      have : δ + δ = 0 := by
        have := congrArg (· + δ) hEq
        simpa [neg_add_cancel] using this.symm
      simpa [two_smul] using this
    exact hδNe ((smul_eq_zero.mp h2δ).resolve_left h2Ne)
  let ε : H.Γ_F →* ℤˣ :=
    { toFun := εFun
      map_one' := by simp [εFun, H.hGalActOne]
      map_mul' := fun g₁ g₂ => by
        have hMul := H.hGalActMul g₁ g₂ δ
        by_cases h1 : H.galAct g₁ δ = δ <;> by_cases h2 : H.galAct g₂ δ = δ
        · have h12 : H.galAct (g₁ * g₂) δ = δ := by rw [hMul, h2, h1]
          simp [εFun, h1, h2, h12]
        · have h2Neg := (hGalSign g₂).resolve_left h2
          have h12 : H.galAct (g₁ * g₂) δ = -δ := by rw [hMul, h2Neg, map_neg, h1]
          simp [εFun, h1, h2, h12, hNegδNe]
        · have h1Neg := (hGalSign g₁).resolve_left h1
          have h12 : H.galAct (g₁ * g₂) δ = -δ := by rw [hMul, h2, h1Neg]
          simp [εFun, h1, h2, h12, hNegδNe]
        · have h1Neg := (hGalSign g₁).resolve_left h1
          have h2Neg := (hGalSign g₂).resolve_left h2
          have h12 : H.galAct (g₁ * g₂) δ = δ := by rw [hMul, h2Neg, map_neg, h1Neg, neg_neg]
          simp [εFun, h1, h2, h12] }
  -- Purely imaginary eigenvalue `star (hodgeEig σ δ) = -hodgeEig σ δ` at EVERY real embedding `σ`.
  have hStarδ : ∀ σ : H.E →+* ℝ, star (H.hodgeEig σ δ) = -H.hodgeEig σ δ := by
    intro σ
    have hSq : (H.hodgeEig σ δ) ^ 2 = Complex.ofReal (σ d₀) := by
      have h1 := congrArg (H.hodgeEig σ) hδSq
      rw [sq, hodgeEig_mul, ← sq, hodgeEig_algebraMap] at h1
      exact h1
    have hReSq : ((H.hodgeEig σ δ).re) ^ 2 - ((H.hodgeEig σ δ).im) ^ 2 = σ d₀ := by
      have := congrArg Complex.re hSq
      simpa [sq, Complex.mul_re] using this
    have hImSq : (H.hodgeEig σ δ).re * (H.hodgeEig σ δ).im +
        (H.hodgeEig σ δ).im * (H.hodgeEig σ δ).re = 0 := by
      have := congrArg Complex.im hSq
      simpa [sq, Complex.mul_im] using this
    have hRe0 : (H.hodgeEig σ δ).re = 0 := by
      rcases mul_eq_zero.mp (show (H.hodgeEig σ δ).re * (H.hodgeEig σ δ).im = 0 by linarith) with
        hRe | hIm
      · exact hRe
      · exfalso
        have hNeg := hSigmaNeg σ
        rw [hIm] at hReSq
        nlinarith [sq_nonneg (H.hodgeEig σ δ).re]
    apply Complex.ext
    · simp [hRe0]
    · simp
  refine ⟨δ, d₀, ε, hSigmaNeg, hδSq, hDecomp, fun g σ x => ?_⟩
  rcases hDecomp x with ⟨a, b, rfl⟩
  have hActX : H.galAct g (algebraMap H.E (rmCommSubalgebra H.ρ) a +
      algebraMap H.E (rmCommSubalgebra H.ρ) b * δ) =
      algebraMap H.E (rmCommSubalgebra H.ρ) a +
      algebraMap H.E (rmCommSubalgebra H.ρ) b * H.galAct g δ := by
    rw [map_add, map_mul, (H.galAct g).commutes a, (H.galAct g).commutes b]
  rw [hActX]
  have hGalδ := hGalActδ g
  by_cases hε : ε g = 1
  · have hε' : εFun g = 1 := hε
    rw [ite_eq_left hε'] at hGalδ
    rw [ite_eq_left hε, hGalδ]
  · have hε' : εFun g ≠ 1 := hε
    rw [ite_eq_right hε'] at hGalδ
    rw [ite_eq_right hε, hGalδ, hodgeEig_add, hodgeEig_algebraMap, hodgeEig_mul,
      hodgeEig_algebraMap, hodgeEig_add, hodgeEig_algebraMap, hodgeEig_mul, hodgeEig_algebraMap]
    have hNegEig : H.hodgeEig σ (-δ) = -H.hodgeEig σ δ := by
      have h0 := hodgeEig_add H σ (-δ) δ
      rw [neg_add_cancel, hodgeEig_zero] at h0
      exact eq_neg_of_add_eq_zero_left h0.symm
    rw [hNegEig, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, ← Complex.star_def, hStarδ σ]

/-- **Bridge A1 (Lemma 3.1 Hodge Real-Multiplication Plane Classification):**
Without assuming simplicity of the abelian variety or full endomorphism algebra equal to `E`,
proves from `H : HodgeRMPlaneContext` (intended for a Zariski-dense rational Betti subgroup of
the connected Mumford–Tate group on `V = E^2`):
1. `D = rmCommSubalgebra H.ρ` is a commutative division algebra (field) over `E`.
2. `1 ≤ dim_E D ≤ 2` (every nonzero element is invertible by Hodge symmetry; `x ↦ x *ᵥ ![1, 0]`
   injects `D ↪ E^2`).
3. `dim_E D = 1 ↔ H.IsAbsIrredAtAllEmb` (scalar-extended centralizer triviality + reductivity
   for `→`; distinct-eigenvalue eigenspace preservation for `←`).
4. `dim_E D = 2 ↔ H.IsTotallyImagCMWithCommonSign` (`D = E[δ]` with `δ² = d₀`, `σ d₀ < 0` at
   ALL real embeddings `σ : E →+* ℝ`, and ONE common Galois sign character `ε : Γ_F →* ℤˣ`).
5. Given `factor`, the dimension identity `hDimEq`, the predicate `isStronglyIrredSL2`,
   and the explicit connected-reductive 2D classification step
   `hConnectedReductiveSL2 : H.IsAbsIrredAtAllEmb ↔ isStronglyIrredSL2` (separating finite
   irreducible representations such as `S_3` from connected reductive `SL_2` groups), directly
   constructs `RMPlaneDichotomyInput` and establishes the dichotomy. -/
theorem lemma_3_1_hodge_plane_classification_bridge_proof (H : HodgeRMPlaneContext)
    (factor : RealMultiplicationFactor)
    (hDimEq : factor.centralizerDimOverE = Module.finrank H.E (rmCommSubalgebra H.ρ))
    (isStronglyIrredSL2 : Prop)
    (hConnectedReductiveSL2 : H.IsAbsIrredAtAllEmb ↔ isStronglyIrredSL2) :
    (∀ x y : rmCommSubalgebra H.ρ, x * y = y * x) ∧
    (∀ x : rmCommSubalgebra H.ρ, x ≠ 0 → ∃ y : rmCommSubalgebra H.ρ, x * y = 1 ∧ y * x = 1) ∧
    (1 ≤ Module.finrank H.E (rmCommSubalgebra H.ρ) ∧
      Module.finrank H.E (rmCommSubalgebra H.ρ) ≤ 2) ∧
    (Module.finrank H.E (rmCommSubalgebra H.ρ) = 1 ↔ H.IsAbsIrredAtAllEmb) ∧
    (Module.finrank H.E (rmCommSubalgebra H.ρ) = 2 ↔ H.IsTotallyImagCMWithCommonSign) ∧
    (∃ I : RMPlaneDichotomyInput,
      I.factor = factor ∧
      I.isStronglyIrredSL2 = isStronglyIrredSL2 ∧
      I.isCMWithCommonSign = H.IsTotallyImagCMWithCommonSign ∧
      (I.isStronglyIrredSL2 ∨ I.isCMWithCommonSign) ∧
      ¬ (I.isStronglyIrredSL2 ∧ I.isCMWithCommonSign)) := by
  have hCommInv := rmComm_comm_and_inv H
  have hBounds := rmComm_finrank_bounds H
  have hDim2Iff : Module.finrank H.E (rmCommSubalgebra H.ρ) = 2 ↔
      H.IsTotallyImagCMWithCommonSign := by
    constructor
    · exact rmComm_dim2_implies_cm H
    · rintro ⟨δ, d₀, _, hSigmaNeg, hδSq, hDecomp, _⟩
      obtain ⟨σ₀⟩ := H.hRealEmb
      have hNotScalar : ∀ a : H.E, δ ≠ algebraMap H.E (rmCommSubalgebra H.ρ) a := by
        intro a hEq
        have hSq : (algebraMap H.E (rmCommSubalgebra H.ρ) a) ^ 2 =
            algebraMap H.E (rmCommSubalgebra H.ρ) d₀ := hEq ▸ hδSq
        have hEig := congrArg (H.hodgeEig σ₀) hSq
        rw [sq, hodgeEig_mul, hodgeEig_algebraMap, hodgeEig_algebraMap] at hEig
        have hReal : σ₀ a * σ₀ a = σ₀ d₀ := by
          have := congrArg Complex.re hEig
          simpa [Complex.mul_re] using this
        have hNeg := hSigmaNeg σ₀
        nlinarith [sq_nonneg (σ₀ a)]
      have hLinInd : LinearIndependent H.E ![(1 : rmCommSubalgebra H.ρ), δ] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hEq : c 0 • (1 : rmCommSubalgebra H.ρ) + c 1 • δ = 0 := by
          simpa [Fin.sum_univ_two] using hc
        have hc1 : c 1 = 0 := by
          by_contra hNe
          apply hNotScalar (-(c 1)⁻¹ * c 0)
          have h1 : c 1 • δ = -(c 0 • (1 : rmCommSubalgebra H.ρ)) := eq_neg_of_add_eq_zero_right hEq
          calc
            δ = (c 1)⁻¹ • (c 1 • δ) := by rw [smul_smul, inv_mul_cancel₀ hNe, one_smul]
            _ = (c 1)⁻¹ • (-(c 0 • (1 : rmCommSubalgebra H.ρ))) := by rw [h1]
            _ = (-(c 1)⁻¹ * c 0) • (1 : rmCommSubalgebra H.ρ) := by
                  rw [smul_neg, ← neg_smul, smul_smul]
            _ = algebraMap H.E (rmCommSubalgebra H.ρ) (-(c 1)⁻¹ * c 0) :=
                  (Algebra.algebraMap_eq_smul_one _).symm
        have hc0 : c 0 = 0 := by
          rw [hc1, zero_smul, add_zero] at hEq
          have h1Ne : (1 : rmCommSubalgebra H.ρ) ≠ 0 := by
            intro h
            have := congrFun (congrFun (congrArg Subtype.val h) 0) 0
            simp at this
          exact (smul_eq_zero.mp hEq).resolve_right h1Ne
        intro i; fin_cases i <;> assumption
      have hGe2 : 2 ≤ Module.finrank H.E (rmCommSubalgebra H.ρ) := by
        have h1 := Submodule.finrank_le (Submodule.span H.E (Set.range ![(1 : rmCommSubalgebra H.ρ), δ]))
        rw [finrank_span_eq_card hLinInd] at h1
        simpa using h1
      omega
  have hDim1Iff : Module.finrank H.E (rmCommSubalgebra H.ρ) = 1 ↔ H.IsAbsIrredAtAllEmb := by
    constructor
    · intro hDim1 σ W hWInv
      obtain ⟨W', hW'Inv, hCompl⟩ := H.hReductive σ W hWInv
      -- Projection `P : ℂ² → ℂ²` onto `W` along `W'` commutes with `rmMatExt σ (H.ρ g)`.
      let projL : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
        W.subtype.comp (Submodule.projectionOnto W W' hCompl)
      let P : Matrix (Fin 2) (Fin 2) ℂ := LinearMap.toMatrix' projL
      have hPMulVec : ∀ v, P *ᵥ v = projL v := fun v => by
        simp [P, LinearMap.toMatrix'_mulVec]
      have hProjLeft : ∀ v, v ∈ W → projL v = v := fun v hv => by
        change (Submodule.projectionOnto W W' hCompl (⟨v, hv⟩ : W)).1 = v
        rw [Submodule.projectionOnto_apply_left hCompl ⟨v, hv⟩]
      have hProjRight : ∀ v, v ∈ W' → projL v = 0 := fun v hv => by
        change (Submodule.projectionOnto W W' hCompl (⟨v, hv⟩ : W')).1 = 0
        rw [Submodule.projectionOnto_apply_right hCompl ⟨v, hv⟩]
        rfl
      have hPComm : ∀ g : H.Γ_geom, P * rmMatExt σ (H.ρ g) = rmMatExt σ (H.ρ g) * P := by
        intro g
        ext i j
        have hVec : ∀ v : Fin 2 → ℂ, (P * rmMatExt σ (H.ρ g)) *ᵥ v =
            (rmMatExt σ (H.ρ g) * P) *ᵥ v := by
          intro v
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPMulVec, hPMulVec]
          have hv : v ∈ W ⊔ W' := by rw [hCompl.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hv with ⟨w, hw, w', hw', rfl⟩
          have hProjV : projL (w + w') = w := by
            rw [map_add, hProjLeft w hw, hProjRight w' hw', add_zero]
          have hProjAct : projL (rmMatExt σ (H.ρ g) *ᵥ (w + w')) = rmMatExt σ (H.ρ g) *ᵥ w := by
            rw [Matrix.mulVec_add, map_add, hProjLeft _ (hWInv g w hw),
              hProjRight _ (hW'Inv g w' hw'), add_zero]
          rw [hProjV, hProjAct]
        have := congrFun (hVec (Pi.single j 1)) i
        simpa [Matrix.mulVec_single] using this
      obtain ⟨c, hPEq⟩ := rmComm_dim1_scalar_ext H hDim1 σ P hPComm
      have hIdem : ∀ v, projL (projL v) = projL v := fun v =>
        hProjLeft (projL v) (Submodule.projectionOnto W W' hCompl v).2
      have hcSq : c * c = c := by
        have h1 := congrFun (hIdem ![1, 0]) 0
        have h2 : ∀ v, projL v = c • v := fun v => by
          rw [← hPMulVec, hPEq, Matrix.smul_mulVec, Matrix.one_mulVec]
        simpa [h2, mul_comm] using h1
      rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hcSq) with hc0 | hc1
      · left
        ext v
        simp only [Submodule.mem_bot]
        constructor
        · intro hv
          have h1 : projL v = v := hProjLeft v hv
          have h2 : projL v = 0 := by
            rw [← hPMulVec, hPEq, hc0, zero_smul, Matrix.zero_mulVec]
          exact h1.symm.trans h2
        · rintro rfl; exact W.zero_mem
      · right
        have hc1' : c = 1 := sub_eq_zero.mp hc1
        ext v
        simp only [Submodule.mem_top, iff_true]
        have h1 : projL v = v := by
          rw [← hPMulVec, hPEq, hc1', one_smul, Matrix.one_mulVec]
        rw [← h1]
        exact (Submodule.projectionOnto W W' hCompl v).2
    · intro hAbsIrred
      -- If `dim_E D ≠ 1`, then `dim_E D = 2`, so `D = E[δ]` and `ℂ · hodgeVec σ` is a proper
      -- nontrivial invariant line for `rmMatExt σ (H.ρ g)`, contradicting `hAbsIrred`!
      by_contra hNe1
      have hDim2 : Module.finrank H.E (rmCommSubalgebra H.ρ) = 2 := by omega
      obtain ⟨δ, d₀, _, hSigmaNeg, hδSq, _, _⟩ := hDim2Iff.mp hDim2
      obtain ⟨σ⟩ := H.hRealEmb
      let L : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {H.hodgeVec σ}
      have hEigNeStar : H.hodgeEig σ δ ≠ star (H.hodgeEig σ δ) := by
        -- `(hodgeEig σ δ)^2 = σ d₀ < 0` cannot be real!
        intro hEq
        have hSq : (H.hodgeEig σ δ) ^ 2 = Complex.ofReal (σ d₀) := by
          have h1 := congrArg (H.hodgeEig σ) hδSq
          rw [sq, hodgeEig_mul, ← sq, hodgeEig_algebraMap] at h1
          exact h1
        have hIm0 : (H.hodgeEig σ δ).im = 0 := by
          have := congrArg Complex.im hEq
          simp at this
          linarith
        have hReSq : ((H.hodgeEig σ δ).re) ^ 2 = σ d₀ := by
          have := congrArg Complex.re hSq
          simpa [sq, Complex.mul_re, hIm0] using this
        have hNeg := hSigmaNeg σ
        nlinarith [sq_nonneg (H.hodgeEig σ δ).re]
      have hLInv : ∀ g : H.Γ_geom, ∀ v ∈ L, rmMatExt σ (H.ρ g) *ᵥ v ∈ L := by
        intro g v hv
        rcases Submodule.mem_span_singleton.mp hv with ⟨a, rfl⟩
        rw [Matrix.mulVec_smul]
        apply Submodule.smul_mem
        -- Write `rmMatExt σ (H.ρ g) *ᵥ hodgeVec σ = c₀ • hodgeVec σ + c₁ • star (hodgeVec σ)`.
        have hSpan : Submodule.span ℂ (Set.range ![H.hodgeVec σ, star (H.hodgeVec σ)]) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_eq_card (H.hHodgeSplit σ)]
          simp
        have hRange : Set.range ![H.hodgeVec σ, star (H.hodgeVec σ)] =
            {H.hodgeVec σ, star (H.hodgeVec σ)} := by
          ext z; simp; tauto
        have hMem : rmMatExt σ (H.ρ g) *ᵥ H.hodgeVec σ ∈
            Submodule.span ℂ {H.hodgeVec σ, star (H.hodgeVec σ)} := by
          rw [← hRange, hSpan]; trivial
        rcases Submodule.mem_span_pair.mp hMem with ⟨c₀, c₁, hc⟩
        have hExp : rmMatExt σ (H.ρ g) *ᵥ H.hodgeVec σ =
            c₀ • H.hodgeVec σ + c₁ • star (H.hodgeVec σ) := hc.symm
        -- Apply `rmMatExt σ δ.1` to both sides using `δ.1 * ρ g = ρ g * δ.1`.
        have hLHS : rmMatExt σ δ.1 *ᵥ (rmMatExt σ (H.ρ g) *ᵥ H.hodgeVec σ) =
            H.hodgeEig σ δ • (c₀ • H.hodgeVec σ + c₁ • star (H.hodgeVec σ)) := by
          rw [Matrix.mulVec_mulVec, ← rmMatExt_mul, δ.2 g, rmMatExt_mul, ← Matrix.mulVec_mulVec,
            hodgeEig_spec, Matrix.mulVec_smul, hExp]
        have hRHS : rmMatExt σ δ.1 *ᵥ (rmMatExt σ (H.ρ g) *ᵥ H.hodgeVec σ) =
            (H.hodgeEig σ δ * c₀) • H.hodgeVec σ +
            (star (H.hodgeEig σ δ) * c₁) • star (H.hodgeVec σ) := by
          rw [hExp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            hodgeEig_spec, hodgeEig_star_spec, smul_smul, smul_smul, mul_comm c₀, mul_comm c₁]
        have hDiff : (0 : ℂ) • H.hodgeVec σ +
            ((H.hodgeEig σ δ - star (H.hodgeEig σ δ)) * c₁) • star (H.hodgeVec σ) = 0 := by
          have hEq := hLHS.symm.trans hRHS
          rw [smul_add, smul_smul, smul_smul] at hEq
          have hSub := sub_eq_zero.mpr hEq
          have : ((H.hodgeEig σ δ - star (H.hodgeEig σ δ)) * c₁) • star (H.hodgeVec σ) =
              ((H.hodgeEig σ δ * c₀) • H.hodgeVec σ +
                (H.hodgeEig σ δ * c₁) • star (H.hodgeVec σ)) -
              ((H.hodgeEig σ δ * c₀) • H.hodgeVec σ +
                (star (H.hodgeEig σ δ) * c₁) • star (H.hodgeVec σ)) := by
            rw [add_sub_add_left_eq_sub, ← sub_smul, ← sub_mul]
          rw [zero_smul, zero_add, this, hSub]
        have hc1Zero : (H.hodgeEig σ δ - star (H.hodgeEig σ δ)) * c₁ = 0 := by
          have hLin := Fintype.linearIndependent_iff.mp (H.hHodgeSplit σ)
            ![0, (H.hodgeEig σ δ - star (H.hodgeEig σ δ)) * c₁]
            (by simpa [Fin.sum_univ_two] using hDiff)
          simpa using hLin 1
        have hc1 : c₁ = 0 := (mul_eq_zero.mp hc1Zero).resolve_left (sub_ne_zero.mpr hEigNeStar)
        rw [hExp, hc1, zero_smul, add_zero]
        exact Submodule.mem_span_singleton.mpr ⟨c₀, rfl⟩
      have hvNe : H.hodgeVec σ ≠ 0 := by
        intro hv
        exact (H.hHodgeSplit σ).ne_zero (0 : Fin 2) (by simpa using hv)
      have hFinL : Module.finrank ℂ L = 1 := finrank_span_singleton hvNe
      rcases hAbsIrred σ L hLInv with hBot | hTop
      · rw [hBot, finrank_bot] at hFinL; omega
      · rw [hTop, finrank_top, Module.finrank_fin_fun] at hFinL; omega
  let I : RMPlaneDichotomyInput :=
    { factor := factor
      hodgeWeight₀ := 0
      hodgeWeight₁ := 1
      hWeights := ⟨rfl, rfl⟩
      hCommDimBounds := hDimEq.symm ▸ hBounds
      isStronglyIrredSL2 := isStronglyIrredSL2
      hDim1 := hDimEq.symm ▸ (hDim1Iff.trans hConnectedReductiveSL2)
      isCMWithCommonSign := H.IsTotallyImagCMWithCommonSign
      hDim2 := hDimEq.symm ▸ hDim2Iff }
  have hDich1 : I.isStronglyIrredSL2 ∨ I.isCMWithCommonSign := by
    by_cases h1 : Module.finrank H.E (rmCommSubalgebra H.ρ) = 1
    · exact Or.inl (hConnectedReductiveSL2.mp (hDim1Iff.mp h1))
    · exact Or.inr (hDim2Iff.mp (by omega))
  have hDich2 : ¬ (I.isStronglyIrredSL2 ∧ I.isCMWithCommonSign) := by
    rintro ⟨h1, h2⟩
    have := hDim1Iff.mpr (hConnectedReductiveSL2.mpr h1)
    have := hDim2Iff.mpr h2
    omega
  exact ⟨hCommInv.1, hCommInv.2, hBounds, hDim1Iff, hDim2Iff,
    ⟨I, rfl, rfl, rfl, hDich1, hDich2⟩⟩

/-! ### Bridge A2: Lemma 3.2 Regular Trace-Square Zariski-Density Eliminations -/

private lemma sl2TraceWitness_det (t : ℂ) : (sl2TraceWitness t).det = 1 := by
  simp [sl2TraceWitness, Matrix.det_fin_two]

private lemma sl2TraceWitness_trace (t : ℂ) : (sl2TraceWitness t).trace = t := by
  simp [sl2TraceWitness, Matrix.trace, Fin.sum_univ_two]

private noncomputable def traceSqPoly : MvPolynomial (Fin 2 × Fin 2) ℂ :=
  (MvPolynomial.X (0, 0) + MvPolynomial.X (1, 1)) ^ 2

private lemma evalMat_traceSqPoly (A : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMat traceSqPoly A = (Matrix.trace A) ^ 2 := by
  simp [evalMat, traceSqPoly, Matrix.trace, Fin.sum_univ_two]

private noncomputable def finiteTraceSqPoly (S : Finset ℂ) : MvPolynomial (Fin 2 × Fin 2) ℂ :=
  ∏ c ∈ S, (traceSqPoly - MvPolynomial.C c)

private lemma evalMat_finiteTraceSqPoly (S : Finset ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMat (finiteTraceSqPoly S) A = ∏ c ∈ S, ((Matrix.trace A) ^ 2 - c) := by
  simp only [evalMat, finiteTraceSqPoly, map_prod, map_sub, MvPolynomial.eval_C]
  exact Finset.prod_congr rfl fun c _ => by
    change evalMat traceSqPoly A - c = (Matrix.trace A) ^ 2 - c
    rw [evalMat_traceSqPoly]

private noncomputable def diffTraceSqPoly :
    MvPolynomial (Fin 2 × Fin 2 ⊕ Fin 2 × Fin 2) ℂ :=
  (MvPolynomial.X (Sum.inl (0, 0)) + MvPolynomial.X (Sum.inl (1, 1))) ^ 2 -
  (MvPolynomial.X (Sum.inr (0, 0)) + MvPolynomial.X (Sum.inr (1, 1))) ^ 2

private lemma evalMatPair_diffTraceSqPoly (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMatPair diffTraceSqPoly A₁ A₂ = (Matrix.trace A₁) ^ 2 - (Matrix.trace A₂) ^ 2 := by
  simp [evalMatPair, diffTraceSqPoly, Matrix.trace, Fin.sum_univ_two]

/-- Projective-link trace-square invariance across BOTH `±` sign components (including `(I, -I)`). -/
private lemma projective_link_trace_sq_eq (u uInv g : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : u * uInv = 1) (ε : ℤˣ) :
    (Matrix.trace (((ε : ℤ) : ℂ) • (u * g * uInv))) ^ 2 = (Matrix.trace g) ^ 2 := by
  have hInvLeft : uInv * u = 1 := by
    have hDetMul : u.det * uInv.det = 1 := by
      rw [← Matrix.det_mul, hu, Matrix.det_one]
    have hDetNe : u.det ≠ 0 := left_ne_zero_of_mul_eq_one hDetMul
    have hDetExpNe : u 0 0 * u 1 1 - u 0 1 * u 1 0 ≠ 0 := by
      simpa [Matrix.det_fin_two] using hDetNe
    let uAdj : Matrix (Fin 2) (Fin 2) ℂ := !![u 1 1, -u 0 1; -u 1 0, u 0 0]
    have hLeft : (u.det⁻¹ • uAdj) * u = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [uAdj, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]
      · field_simp [hDetExpNe]; ring
      · ring
      · ring
      · field_simp [hDetExpNe]; ring
    have hEq : uInv = u.det⁻¹ • uAdj := by
      calc
        uInv = 1 * uInv := (Matrix.one_mul _).symm
        _ = ((u.det⁻¹ • uAdj) * u) * uInv := by rw [hLeft]
        _ = (u.det⁻¹ • uAdj) * (u * uInv) := Matrix.mul_assoc _ _ _
        _ = (u.det⁻¹ • uAdj) * 1 := by rw [hu]
        _ = u.det⁻¹ • uAdj := Matrix.mul_one _
    rw [hEq, hLeft]
  have hTrConj : Matrix.trace (u * g * uInv) = Matrix.trace g := by
    rw [Matrix.trace_mul_cycle, hInvLeft, Matrix.one_mul]
  rw [Matrix.trace_smul, smul_eq_mul, hTrConj, mul_pow]
  have hεSq : (((ε : ℤ) : ℂ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  rw [hεSq, one_mul]

/-- **Bridge A2 (Lemma 3.2 Regular Trace-Square Polynomial-Vanishing Contradictions):**
Proves from `Z : TraceSquareZariskiContext` (using polynomial-vanishing implications ONLY for
conjugation-invariant or separately conjugation-invariant regular polynomials, with squared-trace
agreement for each same index `i` on the index type `Z.Sample`):
1. `sl2TraceWitness t` has `det = 1` and `trace = t` for every `t : ℂ`.
2. Projective conjugation `ε • (u * g * uInv)` (`ε ∈ {±1}`) preserves `(tr g)^2` on ALL
   components (including `-I`).
3. Every factor `i` has `Z.cls i ≠ .finiteGroup` (the finite-label implication `Z.hFiniteGroup`
   plus `Z.hMeasAlgTraceSq` gives a finite squared-trace image, contradicting `Z.hTraceSqDenseSL2`,
   discharging `MonodromyImageAndTorusContext.hInfinite`).
4. For every pair of distinct indices `i ≠ j`, there EXISTS `s : Z.Sample` separating `i` from `j`
   in BOTH families — `(tr (Z.algRet i s))^2 ≠ (tr (Z.algRet j s))^2` AND
   `(tr (Z.measRet i s))^2 ≠ (tr (Z.measRet j s))^2` (while squared traces agree for each same
   index `i` via `Z.hMeasAlgTraceSq`) — ruling out pointwise projective conjugacy or a fixed
   projective link `IsProjectiveLinkSet` between distinct indices `i ≠ j`. -/
theorem lemma_3_2_trace_square_density_bridge_proof (Z : TraceSquareZariskiContext) :
    (∀ t : ℂ, (sl2TraceWitness t).det = 1 ∧ (sl2TraceWitness t).trace = t) ∧
    (∀ (u uInv g : Matrix (Fin 2) (Fin 2) ℂ), u * uInv = 1 → ∀ ε : ℤˣ,
      (Matrix.trace (((ε : ℤ) : ℂ) • (u * g * uInv))) ^ 2 = (Matrix.trace g) ^ 2) ∧
    (∀ i : Fin Z.r, Z.cls i ≠ .finiteGroup) ∧
    (∀ (i j : Fin Z.r), i ≠ j →
      ∃ s : Z.Sample,
        (Matrix.trace (Z.algRet i s)) ^ 2 ≠ (Matrix.trace (Z.algRet j s)) ^ 2 ∧
        (Matrix.trace (Z.measRet i s)) ^ 2 ≠ (Matrix.trace (Z.measRet j s)) ^ 2) ∧
    (∀ (i j : Fin Z.r), i ≠ j →
      ¬ IsProjectiveLinkSet (Set.range (fun s : Z.Sample => (Z.measRet i s, Z.measRet j s)))) := by
  have hConjTraceSq : ∀ (A u uInv : Matrix (Fin 2) (Fin 2) ℂ), u * uInv = 1 →
      (Matrix.trace (u * A * uInv)) ^ 2 = (Matrix.trace A) ^ 2 := by
    intro A u uInv hu
    simpa using projective_link_trace_sq_eq u uInv A hu 1
  have hUnequal : ∀ (i j : Fin Z.r) (hij : i ≠ j),
      ∃ s : Z.Sample,
        (Matrix.trace (Z.algRet i s)) ^ 2 ≠ (Matrix.trace (Z.algRet j s)) ^ 2 ∧
        (Matrix.trace (Z.measRet i s)) ^ 2 ≠ (Matrix.trace (Z.measRet j s)) ^ 2 := by
    intro i j hij
    have hAlgEx : ∃ s : Z.Sample,
        (Matrix.trace (Z.algRet i s)) ^ 2 ≠ (Matrix.trace (Z.algRet j s)) ^ 2 := by
      by_contra hAllEq
      push Not at hAllEq
      have hConjInv : ∀ (A₁ A₂ u₁ u₁Inv u₂ u₂Inv : Matrix (Fin 2) (Fin 2) ℂ),
          u₁ * u₁Inv = 1 → u₂ * u₂Inv = 1 →
          evalMatPair diffTraceSqPoly (u₁ * A₁ * u₁Inv) (u₂ * A₂ * u₂Inv) =
            evalMatPair diffTraceSqPoly A₁ A₂ := by
        intro A₁ A₂ u₁ u₁Inv u₂ u₂Inv hu₁ hu₂
        rw [evalMatPair_diffTraceSqPoly, evalMatPair_diffTraceSqPoly,
          hConjTraceSq A₁ u₁ u₁Inv hu₁, hConjTraceSq A₂ u₂ u₂Inv hu₂]
      have hVanish : ∀ s : Z.Sample, evalMatPair diffTraceSqPoly (Z.algRet i s) (Z.algRet j s) = 0 := by
        intro s
        rw [evalMatPair_diffTraceSqPoly, hAllEq s, sub_self]
      have h0 := Z.hTraceSqDenseSL2Prod i j hij diffTraceSqPoly hConjInv hVanish
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (sl2TraceWitness 0) Matrix.det_one (sl2TraceWitness_det 0)
      rw [evalMatPair_diffTraceSqPoly, sl2TraceWitness_trace] at h0
      have hTr1 : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
        simp [Matrix.trace]
      rw [hTr1] at h0
      norm_num at h0
    rcases hAlgEx with ⟨s, hs⟩
    refine ⟨s, hs, ?_⟩
    rw [Z.hMeasAlgTraceSq i s, Z.hMeasAlgTraceSq j s]
    exact hs
  refine ⟨fun t => ⟨sl2TraceWitness_det t, sl2TraceWitness_trace t⟩,
    projective_link_trace_sq_eq, fun i hFin => ?_, hUnequal, fun i j hij hLink => ?_⟩
  · have hFinSet : ((fun M : Matrix (Fin 2) (Fin 2) ℂ => (Matrix.trace M) ^ 2) '' Z.measGroup i).Finite :=
      (Z.hFiniteGroup i hFin).image _
    let S : Finset ℂ := hFinSet.toFinset
    have hS : ∀ s : Z.Sample, (Matrix.trace (Z.algRet i s)) ^ 2 ∈ S := by
      intro s
      rw [Set.Finite.mem_toFinset]
      refine ⟨Z.measRet i s, Z.hMeasMem i s, ?_⟩
      exact Z.hMeasAlgTraceSq i s
    have hConjInv : ∀ (A u uInv : Matrix (Fin 2) (Fin 2) ℂ), u * uInv = 1 →
        evalMat (finiteTraceSqPoly S) (u * A * uInv) = evalMat (finiteTraceSqPoly S) A := by
      intro A u uInv hu
      rw [evalMat_finiteTraceSqPoly, evalMat_finiteTraceSqPoly, hConjTraceSq A u uInv hu]
    have hVanish : ∀ s : Z.Sample, evalMat (finiteTraceSqPoly S) (Z.algRet i s) = 0 := by
      intro s
      rw [evalMat_finiteTraceSqPoly]
      exact Finset.prod_eq_zero (hS s) (sub_self _)
    have hAllNat : ∀ n : ℕ, ((n : ℂ) ^ 2) ∈ S := by
      intro n
      have h0 := Z.hTraceSqDenseSL2 i (finiteTraceSqPoly S) hConjInv hVanish
        (sl2TraceWitness (n : ℂ)) (sl2TraceWitness_det (n : ℂ))
      rw [evalMat_finiteTraceSqPoly, sl2TraceWitness_trace] at h0
      rcases Finset.prod_eq_zero_iff.mp h0 with ⟨c, hcS, hcEq⟩
      rw [sub_eq_zero.mp hcEq]
      exact hcS
    have hInj : Function.Injective (fun n : ℕ => (n : ℂ) ^ 2) := by
      intro m n hmn
      have hNat : m ^ 2 = n ^ 2 :=
        Nat.cast_injective (R := ℂ) (by rw [Nat.cast_pow, Nat.cast_pow]; exact hmn)
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) hNat
    have hInf : Set.Infinite (Set.range (fun n : ℕ => (n : ℂ) ^ 2)) :=
      Set.infinite_range_of_injective hInj
    have hSub : Set.range (fun n : ℕ => (n : ℂ) ^ 2) ⊆ (S : Set ℂ) := by
      rintro _ ⟨n, rfl⟩
      exact hAllNat n
    exact hInf (S.finite_toSet.subset hSub)
  · rcases hLink with ⟨u, uInv, hu, hPair⟩
    rcases hUnequal i j hij with ⟨s, _, hMeasNe⟩
    rcases hPair (Z.measRet i s, Z.measRet j s) ⟨s, rfl⟩ with ⟨ε, hε⟩
    dsimp only at hε
    exact hMeasNe (by rw [hε, projective_link_trace_sq_eq u uInv (Z.measRet i s) hu ε])

end RMSatoTate.Proofs
