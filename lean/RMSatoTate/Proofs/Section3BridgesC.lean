-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.ContinuousMap.Algebra
public import RMSatoTate.Defs.Analytic
public import RMSatoTate.Defs.Applications
public import RMSatoTate.Defs.BridgesC
public import RMSatoTate.Defs.Core
public import RMSatoTate.Proofs.Section3Comparison
public import RMSatoTate.Proofs.Section3JointTate

/-!
# Additional Section 3 Bridges (Theorems 3.5 and 3.6)

1. **Bridge C1 (`theorem_3_5_twisted_form_and_pushforward_bridge_proof`):**
   - For ANY continuous homomorphism `φ : A.K →* G'` (no surjectivity needed) and ANY
     continuous finite-dimensional unitary representation `U'` of `G'`, derives the
     quantitative `O(√x log(2x))` bound, exact auxiliary-product Haar mean / fixed-rank
     decomposition, and conditional Haar equidistribution on the SAME sample `A.samples x`.
   - For ANY discrete group `Q_full`, continuous homomorphism `projFull : A.K →* Q_full`,
     continuous unitary representation `U` of `A.K`, and quadratic character `δ : Q_full →* ℤˣ`
     (independent of the conditioning quotient `A.Q`), proves `quadTwistRep U δ projFull` has
     sign-flipping trace `δ(projFull k) * tr(U.ρ k)`, quantitative `O(√x log(2x))` bound, exact
     fixed-rank auxiliary-product Haar mean, and conditional Haar equidistribution on `A.samples x`.

2. **Bridge C2 (`theorem_3_6_kunneth_invariant_span_bridge_proof`):**
   - Proves `invariant_image_of_equivariant_cr`: for any `G`-equivariant linear map
     `f : U →ₗ[ℚ] W` from a completely reducible `G`-module `U`, `f(U^G) = (range f)^G`.
   - Proves central `-1` odd-factor vanishing (`Odd (P.degF s) → P.invPiece = ⊥`).
   - When all factors have even degrees `degF s = 2 * qs s`, lifts every `SL_2`-invariant in
     `W s` through the finite labeled-copy direct sum `⊕_k ((ℚ^2)^{⊗ 2 q_s}) ↠ W s` via
     `invariant_image_of_equivariant_cr`, and expands multi-factor products by multilinearity
     to prove the `hEvenKunnethCup` span inclusion for a supplied piece `P.invPiece`
     (torus/commuting-projection/exterior-power interpretations and assembling each `kunnethTerm`
     from supplied pieces are external).
-/

@[expose] public section

open scoped BigOperators Matrix
open Filter

namespace RMSatoTate.Proofs

open RMSatoTate.Defs

/-! ### Bridge C1: Theorem 3.5 Twisted Forms and Arbitrary Continuous Homomorphisms -/

/-- **Bridge C1 (Theorem 3.5 Forms, Normalized Descended Images, and Quadratic Twists):**
On ONE fixed `A : AllRepJointSatoTateContext`:
1. For ANY compact group `G'` and ANY continuous homomorphism `φ : A.K →* G'` (not required to
   be surjective onto an ambient group, covering normalized descended monodromy images after
   adjoining geometric isogenies):
   - every continuous class function `f : C(G', ℂ)` pulls back to a continuous class function
     `f.comp ⟨φ, hCont⟩` on `A.K` obeying conditional Haar equidistribution on `A.samples x`;
   - every continuous finite-dimensional unitary representation `U'` of `G'` obeys the
     quantitative `O(√x log(2x))` law on `A.samples x` with exact fixed-rank auxiliary-product
     Haar mean `∑ j ∈ s, mult j * (A.repComp j i).clifford.invDimK`.
2. For ANY discrete group `Q_full`, continuous homomorphism `projFull : A.K →* Q_full`,
   continuous unitary representation `U : UnitaryMatrixRep A.K d`, and quadratic character
   `δ : Q_full →* ℤˣ` (independent of the conditioning quotient `A.Q`):
   - `quadTwistRep U δ projFull` has exact sign-flipping trace `δ(projFull k) * tr(U.ρ k)`,
     obeys the quantitative `O(√x log(2x))` law on `A.samples x`, has exact fixed-rank
     auxiliary-product Haar mean, and obeys conditional Haar equidistribution on `A.samples x`. -/
theorem theorem_3_5_twisted_form_and_pushforward_bridge_proof (A : AllRepJointSatoTateContext) :
    (∀ (G' : Type) [Group G'] [TopologicalSpace G'] [CompactSpace G'] [IsTopologicalGroup G']
      (φ : A.K →* G') (hCont : Continuous φ),
      (∀ f : C(G', ℂ), IsClassFunction f → IsClassFunction (f.comp ⟨φ, hCont⟩)) ∧
      (A.C.Nonempty → ∀ f : C(G', ℂ), IsClassFunction f →
        Tendsto (fun x : ℝ =>
          (∑ v ∈ (A.samples x).filter (fun v => A.projQ (A.frobK v) ∈ A.C),
            f (φ (A.frobK v))) / (A.piDC x : ℂ))
          atTop (nhds (A.haarK (A.indicatorCont * f.comp ⟨φ, hCont⟩) / (A.muC : ℂ)))) ∧
      (∀ (d : ℕ) (U' : UnitaryMatrixRep G' d)
        (hUCont : Continuous (fun g : G' => Matrix.trace (U'.ρ g))),
        (fun x : ℝ =>
          A.charSumC ⟨fun k => Matrix.trace (U'.ρ (φ k)), hUCont.comp hCont⟩ x -
            (A.piD x : ℂ) *
              A.haarIntegral ⟨fun k => Matrix.trace (U'.ρ (φ k)), hUCont.comp hCont⟩)
          =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) ∧
        ∃ (s : Finset A.IrredIdx) (mult : A.IrredIdx → ℕ),
          (∀ k : A.K, Matrix.trace (U'.ρ (φ k)) = ∑ j ∈ s, (mult j : ℂ) * A.irredChar j k) ∧
          (∀ i : Fin A.numChars,
            A.haarK (⟨fun k => A.χ i (A.projQ k),
              (continuous_of_discreteTopology (f := A.χ i)).comp A.hProjCont⟩ *
              ⟨fun k => Matrix.trace (U'.ρ (φ k)), hUCont.comp hCont⟩) =
              ∑ j ∈ s, (mult j : ℂ) * ((A.repComp j i).clifford.invDimK : ℂ)) ∧
          (∀ (i : Fin A.numChars) (x : ℝ),
            (∑ v ∈ A.samples x, A.χ i (A.projQ (A.frobK v)) * Matrix.trace (U'.ρ (φ (A.frobK v)))) =
              (A.piD x : ℂ) *
                A.haarK (⟨fun k => A.χ i (A.projQ k),
                  (continuous_of_discreteTopology (f := A.χ i)).comp A.hProjCont⟩ *
                  ⟨fun k => Matrix.trace (U'.ρ (φ k)), hUCont.comp hCont⟩) +
              ∑ j ∈ s, (mult j : ℂ) * (A.repComp j i).complementField.placePrimeSum ∅ x))) ∧
    (∀ (Q_full : Type) [Group Q_full] [TopologicalSpace Q_full] [DiscreteTopology Q_full]
      (projFull : A.K →* Q_full) (_hProjFullCont : Continuous projFull)
      (d : ℕ) (U : UnitaryMatrixRep A.K d)
      (_hUCont : Continuous (fun k : A.K => Matrix.trace (U.ρ k)))
      (δ : Q_full →* ℤˣ),
      let Utw := quadTwistRep U δ projFull
      (∀ k : A.K, Matrix.trace (Utw.ρ k) = (((δ (projFull k) : ℤ) : ℂ)) * Matrix.trace (U.ρ k)) ∧
      ∃ (hTwCont : Continuous (fun k : A.K => Matrix.trace (Utw.ρ k))),
        (fun x : ℝ =>
          A.charSumC ⟨fun k => Matrix.trace (Utw.ρ k), hTwCont⟩ x -
            (A.piD x : ℂ) *
              A.haarIntegral ⟨fun k => Matrix.trace (Utw.ρ k), hTwCont⟩)
          =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) ∧
        (∃ (s : Finset A.IrredIdx) (mult : A.IrredIdx → ℕ),
          (∀ k : A.K, Matrix.trace (Utw.ρ k) = ∑ j ∈ s, (mult j : ℂ) * A.irredChar j k) ∧
          (∀ i : Fin A.numChars,
            A.haarK (⟨fun k => A.χ i (A.projQ k),
              (continuous_of_discreteTopology (f := A.χ i)).comp A.hProjCont⟩ *
              ⟨fun k => Matrix.trace (Utw.ρ k), hTwCont⟩) =
              ∑ j ∈ s, (mult j : ℂ) * ((A.repComp j i).clifford.invDimK : ℂ)) ∧
          (∀ (i : Fin A.numChars) (x : ℝ),
            (∑ v ∈ A.samples x, A.χ i (A.projQ (A.frobK v)) * Matrix.trace (Utw.ρ (A.frobK v))) =
              (A.piD x : ℂ) *
                A.haarK (⟨fun k => A.χ i (A.projQ k),
                  (continuous_of_discreteTopology (f := A.χ i)).comp A.hProjCont⟩ *
                  ⟨fun k => Matrix.trace (Utw.ρ k), hTwCont⟩) +
              ∑ j ∈ s, (mult j : ℂ) * (A.repComp j i).complementField.placePrimeSum ∅ x)) ∧
        (A.C.Nonempty →
          Tendsto (fun x : ℝ =>
            A.charSumC ⟨fun k => Matrix.trace (Utw.ρ k), hTwCont⟩ x / (A.piDC x : ℂ))
            atTop (nhds (A.haarIntegral ⟨fun k => Matrix.trace (Utw.ρ k), hTwCont⟩ /
              (A.muC : ℂ))))) := by
  have hMain := theorem_3_5_all_rep_sato_tate_application A
  have hHaarDecomp : ∀ (f : C(A.K, ℂ)) (s : Finset A.IrredIdx) (mult : A.IrredIdx → ℕ),
      (∀ k : A.K, f k = ∑ j ∈ s, (mult j : ℂ) * A.irredChar j k) →
      ∀ i : Fin A.numChars,
        A.haarK (⟨fun k => A.χ i (A.projQ k),
          (continuous_of_discreteTopology (f := A.χ i)).comp A.hProjCont⟩ * f) =
        ∑ j ∈ s, (mult j : ℂ) * ((A.repComp j i).clifford.invDimK : ℂ) := by
    intro f s mult hf i
    let χCont : C(A.K, ℂ) :=
      ⟨fun k => A.χ i (A.projQ k),
        (continuous_of_discreteTopology (f := A.χ i)).comp A.hProjCont⟩
    have hFunEq : χCont * f = ∑ j ∈ s, (mult j : ℂ) • (χCont * A.irredChar j) := by
      ext k
      simp only [ContinuousMap.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul, hf k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hFunEq, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, A.hRepHaarEqInv j i]
  have hSampleDecomp : ∀ (f : C(A.K, ℂ)) (s : Finset A.IrredIdx) (mult : A.IrredIdx → ℕ),
      (∀ k : A.K, f k = ∑ j ∈ s, (mult j : ℂ) * A.irredChar j k) →
      ∀ (i : Fin A.numChars) (x : ℝ),
        (∑ v ∈ A.samples x, A.χ i (A.projQ (A.frobK v)) * f (A.frobK v)) =
          (A.piD x : ℂ) *
            A.haarK (⟨fun k => A.χ i (A.projQ k),
              (continuous_of_discreteTopology (f := A.χ i)).comp A.hProjCont⟩ * f) +
          ∑ j ∈ s, (mult j : ℂ) * (A.repComp j i).complementField.placePrimeSum ∅ x := by
    intro f s mult hf i x
    rw [hHaarDecomp f s mult hf i]
    have hOne : ∀ j : A.IrredIdx,
        (∑ v ∈ A.samples x, A.χ i (A.projQ (A.frobK v)) * A.irredChar j (A.frobK v)) =
          (A.piD x : ℂ) * ((A.repComp j i).clifford.invDimK : ℂ) +
          (A.repComp j i).complementField.placePrimeSum ∅ x := by
      intro j
      rw [A.hRepSameSampleSum j i x]
      have hPt : ∀ v : A.Sample,
          A.χ i (A.projQ (A.frobK v)) * A.irredChar j (A.frobK v) =
            ((A.repComp j i).clifford.invDimK : ℂ) +
            (A.repComp j i).complementField.bD (A.placeOf j i v) 1 := by
        intro v
        have hMatch := (clifford_orbit_power_trace_match_proof (A.repComp j i).clifford).1
          (A.placeOf j i v) 1 le_rfl
        have hComp := (A.repComp j i).hComplementTrace (A.placeOf j i v) 1 le_rfl
        have hInvEq := (clifford_orbit_power_trace_match_proof (A.repComp j i).clifford).2.2.2.2
        have hTrK := A.hRepTraceK j i v
        have hEqK : (A.repComp j i).clifford.traceK (A.placeOf j i v) 1 =
            ((A.repComp j i).clifford.invDimK : ℂ) +
            (A.repComp j i).complementField.bD (A.placeOf j i v) 1 := by
          rw [← hMatch, hComp, hInvEq]; ring
        exact hTrK.symm.trans hEqK
      calc
        (∑ v ∈ A.samples x, A.χ i (A.projQ (A.frobK v)) * A.irredChar j (A.frobK v))
            = ∑ v ∈ A.samples x, (((A.repComp j i).clifford.invDimK : ℂ) +
                (A.repComp j i).complementField.bD (A.placeOf j i v) 1) :=
              Finset.sum_congr rfl fun v _ => hPt v
        _ = (∑ _v ∈ A.samples x, ((A.repComp j i).clifford.invDimK : ℂ)) +
              ∑ v ∈ A.samples x, (A.repComp j i).complementField.bD (A.placeOf j i v) 1 :=
              Finset.sum_add_distrib
        _ = (A.piD x : ℂ) * ((A.repComp j i).clifford.invDimK : ℂ) +
              ∑ v ∈ A.samples x, (A.repComp j i).complementField.bD (A.placeOf j i v) 1 := by
              simp [AllRepJointSatoTateContext.piD]
    calc
      (∑ v ∈ A.samples x, A.χ i (A.projQ (A.frobK v)) * f (A.frobK v))
          = ∑ v ∈ A.samples x, ∑ j ∈ s,
              (mult j : ℂ) * (A.χ i (A.projQ (A.frobK v)) * A.irredChar j (A.frobK v)) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [hf (A.frobK v), Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j ∈ s, (mult j : ℂ) *
            (∑ v ∈ A.samples x, A.χ i (A.projQ (A.frobK v)) * A.irredChar j (A.frobK v)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ j ∈ s, (mult j : ℂ) *
            ((A.piD x : ℂ) * ((A.repComp j i).clifford.invDimK : ℂ) +
              (A.repComp j i).complementField.placePrimeSum ∅ x) :=
            Finset.sum_congr rfl fun j _ => by rw [hOne j]
      _ = (A.piD x : ℂ) * (∑ j ∈ s, (mult j : ℂ) * ((A.repComp j i).clifford.invDimK : ℂ)) +
            ∑ j ∈ s, (mult j : ℂ) * (A.repComp j i).complementField.placePrimeSum ∅ x := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => by ring
  constructor
  · intro G' _ _ _ _ φ hCont
    have hClassPull : ∀ f : C(G', ℂ), IsClassFunction f → IsClassFunction (f.comp ⟨φ, hCont⟩) := by
      intro f hf g k
      change f (φ (g * k * g⁻¹)) = f (φ k)
      rw [map_mul φ, map_mul φ, map_inv φ]
      exact hf (φ g) (φ k)
    refine ⟨hClassPull, ?_, ?_⟩
    · intro hNon f hf
      simpa [AllRepJointSatoTateContext.charSumC, AllRepJointSatoTateContext.haarIntegral] using
        hMain.2.1 hNon (f.comp ⟨φ, hCont⟩) (hClassPull f hf)
    · intro d U' hUCont
      let Upull : UnitaryMatrixRep A.K d := U'.comp φ
      have hPullCont : Continuous (fun k : A.K => Matrix.trace (Upull.ρ k)) :=
        hUCont.comp hCont
      have hBound := hMain.1 d Upull hPullCont
      obtain ⟨s, mult, hDec⟩ := A.hExactDecomp d Upull hPullCont
      let fPull : C(A.K, ℂ) := ⟨fun k => Matrix.trace (U'.ρ (φ k)), hPullCont⟩
      refine ⟨hBound, s, mult, hDec,
        hHaarDecomp fPull s mult hDec,
        hSampleDecomp fPull s mult hDec⟩
  · intro Q_full _ _ _ projFull hProjFullCont d U hUCont δ
    let Utw := quadTwistRep U δ projFull
    have hTrEq : ∀ k : A.K,
        Matrix.trace (Utw.ρ k) = (((δ (projFull k) : ℤ) : ℂ)) * Matrix.trace (U.ρ k) := by
      intro k
      change Matrix.trace ((((δ (projFull k) : ℤ) : ℂ)) • U.ρ k) = _
      rw [Matrix.trace_smul, smul_eq_mul]
    have hTwCont : Continuous (fun k : A.K => Matrix.trace (Utw.ρ k)) := by
      have hFun : (fun k : A.K => Matrix.trace (Utw.ρ k)) =
          fun k => (((δ (projFull k) : ℤ) : ℂ)) * Matrix.trace (U.ρ k) := funext hTrEq
      rw [hFun]
      exact ((continuous_of_discreteTopology (f := fun q : Q_full => (((δ q : ℤ) : ℂ)))).comp
        hProjFullCont).mul hUCont
    have hBound := hMain.1 d Utw hTwCont
    obtain ⟨s, mult, hDec⟩ := A.hExactDecomp d Utw hTwCont
    let fTw : C(A.K, ℂ) := ⟨fun k => Matrix.trace (Utw.ρ k), hTwCont⟩
    have hTwClass : IsClassFunction fTw := by
      intro g k
      change Matrix.trace (Utw.ρ (g * k * g⁻¹)) = Matrix.trace (Utw.ρ k)
      rw [map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one,
        Matrix.one_mul]
    exact ⟨hTrEq, hTwCont, hBound,
      ⟨s, mult, hDec, hHaarDecomp fTw s mult hDec, hSampleDecomp fTw s mult hDec⟩,
      fun hNon => hMain.2.1 hNon fTw hTwClass⟩

/-! ### Bridge C2: Theorem 3.6 Multi-Factor Künneth Invariant Factorization & Exterior-Power Lift -/

/-- Under complete reducibility of `actU`, any `G`-equivariant linear map `f : U →ₗ[ℚ] W`
maps `U^G` onto `(range f)^G`. -/
private lemma invariant_image_of_equivariant_cr {G U W : Type*} [Group G]
    [AddCommGroup U] [Module ℚ U] [AddCommGroup W] [Module ℚ W]
    (actU : G → (U →ₗ[ℚ] U)) (actW : G → (W →ₗ[ℚ] W))
    (hCR : IsCompletelyReducibleQ actU)
    (f : U →ₗ[ℚ] W) (hEquiv : ∀ g u, f (actU g u) = actW g (f u)) :
    ∀ w ∈ LinearMap.range f, w ∈ linearFixedSubspaceQ actW →
      ∃ u ∈ linearFixedSubspaceQ actU, f u = w := by
  have hKerInv : ∀ g : G, ∀ u ∈ LinearMap.ker f, actU g u ∈ LinearMap.ker f := by
    intro g u hu
    rw [LinearMap.mem_ker] at hu ⊢
    rw [hEquiv, hu, map_zero]
  obtain ⟨U', hU'Inv, hCompl⟩ := hCR (LinearMap.ker f) hKerInv
  intro w hwRan hwFix
  rcases hwRan with ⟨v, rfl⟩
  have hv : v ∈ LinearMap.ker f ⊔ U' := by rw [hCompl.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hv with ⟨v₀, hv₀, u, hu, rfl⟩
  have hfu : f u = f (v₀ + u) := by
    rw [map_add, LinearMap.mem_ker.mp hv₀, zero_add]
  refine ⟨u, ?_, hfu⟩
  intro g
  have hDiffU' : actU g u - u ∈ U' := U'.sub_mem (hU'Inv g u hu) hu
  have hDiffKer : actU g u - u ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, hEquiv, hfu, hwFix g, sub_self]
  have hDiffBot : actU g u - u ∈ (⊥ : Submodule ℚ U) := by
    rw [← hCompl.inf_eq_bot]
    exact ⟨hDiffKer, hDiffU'⟩
  exact sub_eq_zero.mp ((Submodule.mem_bot ℚ).mp hDiffBot)

/-- Complete reducibility is preserved by finite direct sums `Fin N → U`. -/
private lemma isCompletelyReducibleQ_pi {G U : Type*} [Group G]
    [AddCommGroup U] [Module ℚ U] (actU : G → (U →ₗ[ℚ] U))
    (hCR : IsCompletelyReducibleQ actU) (N : ℕ) :
    IsCompletelyReducibleQ (fun g : G =>
      ({ toFun := fun x k => actU g (x k)
         map_add' := fun x y => by ext k; simp [map_add]
         map_smul' := fun r x => by ext k; simp [map_smul] } :
        (Fin N → U) →ₗ[ℚ] (Fin N → U))) := by
  induction N with
  | zero =>
    intro W _
    refine ⟨⊥, fun _ x hv => by
      have hv0 : x = 0 := (Submodule.mem_bot ℚ).mp hv
      rw [hv0, map_zero]; exact Submodule.zero_mem _, ?_⟩
    have hWBot : W = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨fun _ => Subsingleton.elim x 0, fun h => h ▸ W.zero_mem⟩
    rw [hWBot]
    have hBotTop : (⊥ : Submodule ℚ (Fin 0 → U)) = ⊤ := by
      ext x; simp [Subsingleton.elim x 0]
    exact ⟨by simp, by simp [hBotTop]⟩
  | succ n ih =>
    -- Split `Fin (n + 1) → U` as `U × (Fin n → U)` via `cons`/`tail` and build a complement
    -- in two steps (projection onto `Fin n → U`, then kernel `U`).
    let actPi : ∀ m, G → ((Fin m → U) →ₗ[ℚ] (Fin m → U)) := fun m g =>
      { toFun := fun x k => actU g (x k)
        map_add' := fun x y => by ext k; simp [map_add]
        map_smul' := fun r x => by ext k; simp [map_smul] }
    let headMap : (Fin (n + 1) → U) →ₗ[ℚ] U :=
      { toFun := fun x => x 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let tailMap : (Fin (n + 1) → U) →ₗ[ℚ] (Fin n → U) :=
      { toFun := fun x i => x i.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let inlMap : U →ₗ[ℚ] (Fin (n + 1) → U) :=
      { toFun := fun u => Fin.cons u (fun _ => 0)
        map_add' := fun u v => by ext k; refine Fin.cases rfl (fun _ => by simp) k
        map_smul' := fun r u => by ext k; refine Fin.cases rfl (fun _ => by simp) k }
    intro W hWInv
    -- Step A: Invariant complement `W₀'` of `W₀ = inlMap⁻¹(W)` inside `U`.
    let W₀ : Submodule ℚ U := W.comap inlMap
    have hW₀Inv : ∀ g : G, ∀ u ∈ W₀, actU g u ∈ W₀ := by
      intro g u hu
      change inlMap (actU g u) ∈ W
      have hEq : inlMap (actU g u) = actPi (n + 1) g (inlMap u) := by
        ext k; refine Fin.cases rfl (fun _ => by simp [inlMap, actPi]) k
      rw [hEq]
      exact hWInv g (inlMap u) hu
    obtain ⟨W₀', hW₀'Inv, hCompl₀⟩ := hCR W₀ hW₀Inv
    -- Step B: Invariant complement `W₁'` of `W₁ = tailMap(W)` inside `Fin n → U`.
    let W₁ : Submodule ℚ (Fin n → U) := W.map tailMap
    have hW₁Inv : ∀ g : G, ∀ y ∈ W₁, actPi n g y ∈ W₁ := by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨actPi (n + 1) g x, hWInv g x hx, rfl⟩
    obtain ⟨W₁', hW₁'Inv, hCompl₁⟩ := ih W₁ hW₁Inv
    -- Step C: Lift `W₁'` via zero head? Better: `W₁` is the image of `W`; take the direct sum
    -- `W' := inlMap(W₀') ⊔ {x | tailMap x ∈ W₁' ∧ headMap x = 0}`?
    -- Wait: to cover `W`, every `x` has `tailMap x = y + y'` with `y = tailMap w` (`w ∈ W`)
    -- and `y' ∈ W₁'`, so `x - w - (0, y')` has zero tail -> lies in `inlMap(U) = inlMap(W₀) ⊕ inlMap(W₀')`!
    -- YES!! `inrMap : (Fin n → U) →ₗ[ℚ] (Fin (n + 1) → U)` sending `y ↦ Fin.cons 0 y` is `G`-equivariant!
    let inrMap : (Fin n → U) →ₗ[ℚ] (Fin (n + 1) → U) :=
      { toFun := fun y => Fin.cons 0 y
        map_add' := fun y₁ y₂ => by ext k; refine Fin.cases (by simp) (fun _ => rfl) k
        map_smul' := fun r y => by ext k; refine Fin.cases (by simp) (fun _ => rfl) k }
    let W' : Submodule ℚ (Fin (n + 1) → U) := W₀'.map inlMap ⊔ W₁'.map inrMap
    have hW'Inv : ∀ g : G, ∀ x ∈ W', actPi (n + 1) g x ∈ W' := by
      intro g x hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ⟨u, hu, rfl⟩, b, ⟨y, hy, rfl⟩, rfl⟩
      rw [map_add]
      refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
      · refine ⟨actU g u, hW₀'Inv g u hu, ?_⟩
        ext k; refine Fin.cases rfl (fun _ => by simp [inlMap, actPi]) k
      · refine ⟨actPi n g y, hW₁'Inv g y hy, ?_⟩
        ext k; refine Fin.cases (by simp [inrMap, actPi]) (fun _ => rfl) k
    refine ⟨W', hW'Inv, ?_, ?_⟩
    · -- `Disjoint W W'`
      rw [Submodule.disjoint_def]
      intro x hxW hxW'
      rcases Submodule.mem_sup.mp hxW' with ⟨_, ⟨u, hu, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      have hyW₁ : y ∈ W₁ := by
        refine ⟨inlMap u + inrMap y, hxW, ?_⟩
        ext i; simp [tailMap, inlMap, inrMap]
      have hy0 : y = 0 := Submodule.disjoint_def.mp hCompl₁.1 y hyW₁ hy
      have huW₀ : u ∈ W₀ := by
        change inlMap u ∈ W
        simpa [hy0] using hxW
      have hu0 : u = 0 := Submodule.disjoint_def.mp hCompl₀.1 u huW₀ hu
      simp [hu0, hy0]
    · -- `Codisjoint W W'` (`W ⊔ W' = ⊤`)
      rw [codisjoint_iff]
      ext x
      simp only [Submodule.mem_top, iff_true]
      have hTail : tailMap x ∈ W₁ ⊔ W₁' := by rw [hCompl₁.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hTail with ⟨_, ⟨w, hwW, rfl⟩, y', hy', hTailEq⟩
      let u0 : U := headMap (x - w - inrMap y')
      have hDiffEq : x - w - inrMap y' = inlMap u0 := by
        ext k
        refine Fin.cases ?_ (fun i => ?_) k
        · simp [u0, headMap, inlMap]
        · have hi := congrFun hTailEq i
          simp only [tailMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply] at hi
          simp only [Pi.sub_apply, inrMap, inlMap, LinearMap.coe_mk, AddHom.coe_mk,
            Fin.cons_succ]
          rw [← hi]
          abel
      have hu0Mem : u0 ∈ W₀ ⊔ W₀' := by rw [hCompl₀.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hu0Mem with ⟨uW, huW, uW', huW', hu0Eq⟩
      have hxEq : x = (w + inlMap uW) + (inlMap uW' + inrMap y') := by
        have h1 : x = w + inrMap y' + inlMap u0 := by
          rw [← hDiffEq]; abel
        rw [h1, ← hu0Eq, map_add]; abel
      rw [hxEq]
      exact Submodule.add_mem_sup (W.add_mem hwW huW)
        (Submodule.add_mem_sup (⟨uW', huW', rfl⟩ : inlMap uW' ∈ W₀'.map inlMap)
          (⟨y', hy', rfl⟩ : inrMap y' ∈ W₁'.map inrMap))

/-- Helper: multilinear expansion of a product of finite sums in a ring `A`. -/
private lemma list_prod_in_span_of_factors {A : Type*} [Ring A] [Algebra ℚ A]
    (r : ℕ) (S : Fin r → Set A) (xs : Fin r → A)
    (hxs : ∀ s : Fin r, xs s ∈ Submodule.span ℚ (S s)) :
    (List.ofFn xs).prod ∈
      Submodule.span ℚ {a : A | ∃ ys : Fin r → A, (∀ s, ys s ∈ S s) ∧ a = (List.ofFn ys).prod} := by
  induction r with
  | zero =>
    apply Submodule.subset_span
    exact ⟨Fin.elim0, fun s => Fin.elim0 s, rfl⟩
  | succ n ih =>
    have hInit := ih (fun s => S s.castSucc) (fun s => xs s.castSucc) (fun s => hxs s.castSucc)
    have hLast := hxs (Fin.last n)
    have hListEq : (List.ofFn xs).prod = (List.ofFn (fun s : Fin n => xs s.castSucc)).prod *
        xs (Fin.last n) := by
      rw [List.ofFn_succ', List.prod_concat]
    rw [hListEq]
    refine Submodule.span_induction (p := fun a _ =>
      a * xs (Fin.last n) ∈ Submodule.span ℚ
        {c : A | ∃ ys : Fin (n + 1) → A, (∀ s, ys s ∈ S s) ∧ c = (List.ofFn ys).prod})
      ?_ ?_ ?_ ?_ hInit
    · rintro _ ⟨ys, hys, rfl⟩
      refine Submodule.span_induction (p := fun b _ =>
        (List.ofFn ys).prod * b ∈ Submodule.span ℚ
          {c : A | ∃ zs : Fin (n + 1) → A, (∀ s, zs s ∈ S s) ∧ c = (List.ofFn zs).prod})
        ?_ ?_ ?_ ?_ hLast
      · intro b hb
        apply Submodule.subset_span
        refine ⟨Fin.snoc ys b, fun s => ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun i => ?_) s
          · simpa [Fin.snoc_last] using hb
          · simpa [Fin.snoc_castSucc] using hys i
        · rw [List.ofFn_succ', List.prod_concat]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
      · simp
      · intro b₁ b₂ _ _ hb₁ hb₂
        rw [mul_add]; exact Submodule.add_mem _ hb₁ hb₂
      · intro c b _ hb
        rw [mul_smul_comm]; exact Submodule.smul_mem _ c hb
    · simp
    · intro a₁ a₂ _ _ ha₁ ha₂
      rw [add_mul]; exact Submodule.add_mem _ ha₁ ha₂
    · intro c a _ ha
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- **Bridge C2 (Theorem 3.6 Multi-Factor Künneth Invariant Factorization & Exterior-Power Lift):**
On any `KunnethPieceData` `P` inside an abstract `ℚ`-algebra with indexed subspaces
`L : LabeledCopyRealizationContext` (distinct from a grading):
1. **Equivariant invariant lift:** Under complete reducibility of `actU`, any `G`-equivariant
   linear map `f : U →ₗ[ℚ] W` maps `U^G` onto `(range f)^G`.
2. **Odd-factor vanishing:** If ANY single factor `s : Fin P.r` has `Odd (P.degF s)`, then
   `linearFixedSubspaceQ (P.actW s) = ⊥` and **`P.invPiece = ⊥`**.
3. **Even-factor `hEvenKunnethCup` span inclusion for a supplied piece `P.invPiece`:** When every
   factor degree is even (`P.degF s = 2 * qs s`), lifting each `(P.W s)^{SL_2}` through the finite
   labeled-copy `SL_2`-equivariant surjection `⊕_k ((ℚ^2)^{⊗ 2 qs s}) ↠ P.W s` and expanding
   multi-factor products proves the `hEvenKunnethCup` span inclusion for `P.invPiece`:
   `Submodule.span ℚ {v | ∃ r qs ι Ts z, gradedCupDeg ... = 2*j ∧ z ∈ cmHodgeAlg ... ∧ v.1 = z.1 * ∏ cupTensor ...}`
   (identifying/assembling each `kunnethTerm` from supplied pieces is external). -/
theorem theorem_3_6_kunneth_invariant_span_bridge_proof
    {L : LabeledCopyRealizationContext}
    {cmHodgeAlg : ∀ d, Submodule ℚ (L.H d)}
    {nonCMIdx : ℕ → Type}
    {gen : ∀ q : ℕ, nonCMIdx q → Fin (2 * q) → Fin 2 → L.A}
    {j p : ℕ} (P : KunnethPieceData L cmHodgeAlg nonCMIdx gen j p) :
    ((∃ s : Fin P.r, Odd (P.degF s)) → P.invPiece = ⊥) ∧
    (∀ qs : Fin P.r → ℕ, (∀ s : Fin P.r, P.degF s = 2 * qs s) →
      P.invPiece ≤
        Submodule.span ℚ
          {v : L.H (2 * j) | ∃ (r : ℕ) (qs' : Fin r → ℕ)
            (ι : ∀ i : Fin r, nonCMIdx (qs' i))
            (Ts : ∀ i : Fin r, sl2TensorInvSubspace (qs' i))
            (z : L.H (2 * (j - p))),
            gradedCupDeg (2 * (j - p)) r qs' = 2 * j ∧
            z ∈ cmHodgeAlg (2 * (j - p)) ∧
            v.1 = z.1 * (List.ofFn (fun i : Fin r =>
              L.cupTensor (qs' i) (gen (qs' i) (ι i)) (Ts i).1)).prod}) := by
  constructor
  · rintro ⟨s₀, hOdd⟩
    have hNeg1 : (-1 : ℚ) ^ P.degF s₀ = -1 := Odd.neg_one_pow hOdd
    have hProj0 : ∀ x : P.W s₀, P.projW s₀ x = 0 := by
      intro x
      have hFix : P.actW s₀ (-1 : SL2Q) (P.projW s₀ x) = P.projW s₀ x :=
        P.hProjWInv s₀ x (-1 : SL2Q)
      rw [P.hCentralParity s₀, hNeg1, neg_one_smul] at hFix
      have h2 : (2 : ℚ) • P.projW s₀ x = 0 := by
        rw [two_smul]
        have : P.projW s₀ x + P.projW s₀ x = -P.projW s₀ x + P.projW s₀ x := by
          conv_lhs => arg 1; rw [← hFix]
        rw [this, neg_add_cancel]
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [eq_bot_iff]
    refine P.hInvPieceSpan.trans ?_
    rw [Submodule.span_le]
    rintro v ⟨z, xs, hv⟩
    change v ∈ (⊥ : Submodule ℚ (L.H (2 * j)))
    rw [Submodule.mem_bot]
    apply Subtype.ext
    change v.1 = 0
    rw [hv]
    have h0Mem : (0 : L.A) ∈ List.ofFn (fun s : Fin P.r => P.toA s (P.projW s (xs s))) := by
      rw [List.mem_ofFn]
      exact ⟨s₀, by rw [hProj0, map_zero]⟩
    have hProd0 : (List.ofFn (fun s : Fin P.r => P.toA s (P.projW s (xs s)))).prod = 0 :=
      List.prod_eq_zero h0Mem
    rw [hProd0, mul_zero]
  · intro qs hqs
    -- Prove `gradedCupDeg (2 * (j - p)) P.r qs = 2 * j` from `P.hDegSum`.
    have hGradedDeg : gradedCupDeg (2 * (j - p)) P.r qs = 2 * j := by
      have hGen : ∀ (m : ℕ) (f : Fin m → ℕ),
          gradedCupDeg (2 * (j - p)) m f = 2 * (j - p) + ∑ s : Fin m, 2 * f s := by
        intro m
        induction m with
        | zero => intro f; simp [gradedCupDeg]
        | succ k ih =>
          intro f
          simp only [gradedCupDeg, ih, Fin.sum_univ_castSucc, add_assoc]
      rw [hGen P.r qs]
      have hSumEq : (∑ s : Fin P.r, 2 * qs s) = ∑ s : Fin P.r, P.degF s :=
        Finset.sum_congr rfl fun s _ => (hqs s).symm
      rw [hSumEq, P.hDegSum]
    -- For each factor `s`, lift `P.toA s (P.projW s (xs s))` into the span of
    -- `{a | ∃ w_s ι T, w_s ∈ (P.W s)^{SL_2} ∧ a = P.toA s w_s ∧ a = L.cupTensor ...}`.
    let S_fac : Fin P.r → Set L.A := fun s =>
      {a : L.A | ∃ (w_s : P.W s) (ι : nonCMIdx (qs s)) (T : sl2TensorInvSubspace (qs s)),
        w_s ∈ linearFixedSubspaceQ (P.actW s) ∧
        a = P.toA s w_s ∧ a = L.cupTensor (qs s) (gen (qs s) ι) T.1}
    have hFactorLift : ∀ (s : Fin P.r) (x : P.W s),
        P.toA s (P.projW s x) ∈ Submodule.span ℚ (S_fac s) := by
      intro s x
      obtain ⟨N, ι, copyCup, hEquiv, hToA, hSupTop⟩ := P.hEvenFactorLift s (qs s) (hqs s)
      let sumMap : (Fin N → ((Fin (2 * qs s) → Fin 2) → ℚ)) →ₗ[ℚ] P.W s :=
        { toFun := fun f => ∑ k : Fin N, copyCup k (f k)
          map_add' := fun f g => by simp [map_add, Finset.sum_add_distrib]
          map_smul' := fun r f => by simp [map_smul, Finset.smul_sum] }
      have hSumSurj : LinearMap.range sumMap = ⊤ := by
        rw [eq_top_iff, ← hSupTop, iSup_le_iff]
        rintro k _ ⟨T, rfl⟩
        refine ⟨Pi.single k T, ?_⟩
        simp only [sumMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'; simp [Pi.single_eq_of_ne hk']
        · intro hk; exact absurd (Finset.mem_univ k) hk
      let actPi : SL2Q → ((Fin N → ((Fin (2 * qs s) → Fin 2) → ℚ)) →ₗ[ℚ]
          (Fin N → ((Fin (2 * qs s) → Fin 2) → ℚ))) := fun g =>
        { toFun := fun f k => sl2TensorActLinear (qs s) g (f k)
          map_add' := fun f₁ f₂ => by ext k; simp [map_add]
          map_smul' := fun r f => by ext k; simp [map_smul] }
      have hSumEquiv : ∀ g f, sumMap (actPi g f) = P.actW s g (sumMap f) := by
        intro g f
        simp only [sumMap, actPi, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
        refine Finset.sum_congr rfl fun k _ => hEquiv k g (f k)
      have hRanMem : P.projW s x ∈ LinearMap.range sumMap := by rw [hSumSurj]; trivial
      obtain ⟨f, hfFix, hfEq⟩ := invariant_image_of_equivariant_cr actPi (P.actW s)
        (isCompletelyReducibleQ_pi (sl2TensorActLinear (qs s)) (P.hTensorCR (qs s)) N)
        sumMap hSumEquiv (P.projW s x) hRanMem (P.hProjWInv s x)
      rw [← hfEq]
      simp only [sumMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      have hfkInv : f k ∈ sl2TensorInvSubspace (qs s) := by
        intro A hA
        have hg := congrFun (hfFix ⟨A, hA⟩) k
        exact hg
      have hCopyInv : copyCup k (f k) ∈ linearFixedSubspaceQ (P.actW s) := by
        intro g
        rw [← hEquiv k g (f k)]
        exact congrArg (copyCup k) (congrFun (hfFix g) k)
      exact Submodule.subset_span ⟨copyCup k (f k), ι k, ⟨f k, hfkInv⟩, hCopyInv, rfl, hToA k (f k)⟩
    -- Combine all factors using `list_prod_in_span_of_factors` and lift from `L.A` to `L.H (2*j)`!
    refine P.hInvPieceSpan.trans ?_
    rw [Submodule.span_le]
    rintro v ⟨z, xs, hv⟩
    have hProdSpan := list_prod_in_span_of_factors P.r S_fac
      (fun s => P.toA s (P.projW s (xs s))) (fun s => hFactorLift s (xs s))
    let Target : Set (L.H (2 * j)) :=
      {w : L.H (2 * j) | ∃ (r : ℕ) (qs' : Fin r → ℕ)
        (ι : ∀ i : Fin r, nonCMIdx (qs' i))
        (Ts : ∀ i : Fin r, sl2TensorInvSubspace (qs' i))
        (z₀ : L.H (2 * (j - p))),
        gradedCupDeg (2 * (j - p)) r qs' = 2 * j ∧
        z₀ ∈ cmHodgeAlg (2 * (j - p)) ∧
        w.1 = z₀.1 * (List.ofFn (fun i : Fin r =>
          L.cupTensor (qs' i) (gen (qs' i) (ι i)) (Ts i).1)).prod}
    have hTargetVal : v.1 ∈ (Submodule.span ℚ Target).map (L.H (2 * j)).subtype := by
      rw [hv]
      refine Submodule.span_induction (p := fun a _ =>
        (P.toHZ (P.projZ z)).1 * a ∈ (Submodule.span ℚ Target).map (L.H (2 * j)).subtype)
        ?_ ?_ ?_ ?_ hProdSpan
      · rintro _ ⟨ys, hys, rfl⟩
        choose ws ιs Ts hwsInv hysW hysCup using hys
        have hListW : (List.ofFn ys).prod = (List.ofFn (fun s : Fin P.r => P.toA s (ws s))).prod :=
          congrArg List.prod (congrArg List.ofFn (funext hysW))
        have hListCup : (List.ofFn ys).prod =
            (List.ofFn (fun s : Fin P.r => L.cupTensor (qs s) (gen (qs s) (ιs s)) (Ts s).1)).prod :=
          congrArg List.prod (congrArg List.ofFn (funext hysCup))
        have hMemH : (P.toHZ (P.projZ z)).1 * (List.ofFn ys).prod ∈ L.H (2 * j) := by
          rw [hListW]
          exact P.hPieceMem z ws hwsInv
        refine ⟨⟨(P.toHZ (P.projZ z)).1 * (List.ofFn ys).prod, hMemH⟩, ?_, rfl⟩
        exact Submodule.subset_span
          ⟨P.r, qs, ιs, Ts, P.toHZ (P.projZ z), hGradedDeg, P.hProjZMem z, by
            dsimp only; rw [hListCup]⟩
      · simp
      · intro a₁ a₂ _ _ ha₁ ha₂
        rw [mul_add]; exact Submodule.add_mem _ ha₁ ha₂
      · intro c a _ ha
        rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    rcases hTargetVal with ⟨w, hw, hwEq⟩
    have hvw : v = w := Subtype.ext hwEq.symm
    exact hvw ▸ hw

end RMSatoTate.Proofs
