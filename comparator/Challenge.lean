-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import RMSatoTate.Defs.Analytic
public import RMSatoTate.Defs.Applications
public import RMSatoTate.Defs.Bridges
public import RMSatoTate.Defs.BridgesB
public import RMSatoTate.Defs.BridgesC
public import RMSatoTate.Defs.Core
public import RMSatoTate.Defs.Scope

/-!
# Comparator Challenge File

Identical non-proof imports and exact theorem statements from
`lean/RMSatoTate/Paper/Statements.lean`, with open proof bodies for `lake comparator`.
-/

public section

open scoped BigOperators Matrix
open Filter MeasureTheory
open RMSatoTate.Defs

namespace RMSatoTate.Paper

theorem proposition_2_1_block_crossing
    {G I Q : Type*} [Group G] [MulAction G I] [Group Q] {a : G}
    (M : MarkedRestrictionCrossing G I Q a) (t : ℕ) (g' : G) :
    BlockPermElem.comp (M.phaseElem t (a * g')) M.frobElem = M.phaseElem (t + 1) g' ∧
    ∀ m : ℕ, (BlockPermElem.comp (M.phaseElem t (a ^ m * g'))
      (Nat.iterate (fun x => BlockPermElem.comp x M.frobElem) m BlockPermElem.one)) =
      M.phaseElem (t + m) g' := by
  sorry

theorem proposition_2_1_unit_quaternion (z w : ℂ) (h : IsUnitQuat z w) :
    (unitQuatMat z w).det = 1 ∧
    Matrix.trace (unitQuatMat z w) = (2 * z.re : ℝ) ∧
    unitQuatMat z w * (unitQuatMat z w)ᴴ = 1 := by
  sorry

theorem proposition_2_1_surjectivity_and_return (M : MeasurementGroupContext) :
    Function.Surjective M.π ∧
    1 ≤ M.residueDeg ∧
    returnElem M.tx M.h_p M.residueDeg ∈ M.H_D ∧
    (∀ k : ℕ, 1 ≤ k → k < M.residueDeg → returnElem M.tx M.h_p k ∉ M.H_D) ∧
    (∀ h₀ ∈ M.H_D, returnElem (M.tx * h₀) M.h_p M.residueDeg =
      h₀⁻¹ * returnElem M.tx M.h_p M.residueDeg * h₀) ∧
    (∀ k : ℕ, returnElem (M.h_p ^ k * M.tx) M.h_p M.residueDeg =
      returnElem M.tx M.h_p M.residueDeg) := by
  sorry

theorem proposition_2_1_endo_commutation
    {G C Q : Type*} [Group G] [MulAction G C] [Group Q]
    (b : C → Q) (a₁ a₂ : G) (r₁ r₂ : Q)
    (h₁ : CommutesWithGaloisEndo b a₁ r₁)
    (h₂ : CommutesWithGaloisEndo b a₂ r₂) :
    CommutesWithGaloisEndo b (a₁ * a₂) (r₁ * r₂) ∧
    CommutesWithGaloisEndo b a₁⁻¹ r₁⁻¹ := by
  sorry

theorem theorem_2_2_submodular_split
    {α : Type*} [DistribLattice α] [OrderBot α]
    (S : SubmodularCost α) (P : α) (n : ℕ) (J : Fin n → α)
    (hDisj : Pairwise (fun i j => J i ⊓ J j = ⊥)) :
    (∑ k : Fin n, S.cost (P ⊓ J k)) ≤ S.cost P + ∑ k : Fin n, S.cost (J k) := by
  sorry

theorem theorem_2_2_oscillating_mixture (O : OscillatingIntervalData) (v₁ v₂ : ℝ) :
    (|O.d₁ O.a| / 4 + |O.d₂ O.a| / 4 +
      (∫ y in O.a..O.c, |O.d₁' y|) / 4 + (∫ y in O.a..O.c, |O.d₂' y|) / 4) ≤ 1 ∧
    ∀ t ∈ Set.Icc O.a O.c,
      ((O.d₁ O.a + ∫ y in O.a..t, O.d₁' y) * v₁ +
       (O.d₂ O.a + ∫ y in O.a..t, O.d₂' y) * v₂) / 4 =
      (O.d₁ t * v₁ + O.d₂ t * v₂) / 4 := by
  sorry

theorem theorem_2_2_unitary_correlation
    {H : Type*} [Group H] {d : ℕ} (U : UnitaryMatrixRep H d) (g h : H)
    (X l : ℝ) (hlX : l ≤ X) :
    (∑ r : Fin d, ∑ s : Fin d, (star (U.ρ g r s) * U.ρ (g * h) r s).re) =
      (Matrix.trace (U.ρ h)).re ∧
    (∫ t in (0 : ℝ)..(X - l),
      Real.exp (-t / 2) * Real.exp (-(t + l) / 2) * Real.exp t) =
      (X - l) * Real.exp (-l / 2) := by
  sorry

theorem theorem_2_2_prime_estimates (E : PrimeEstimateContext) :
    (∃ C_U : ℝ, 0 ≤ C_U ∧ ∀ α : ℝ, ∀ X : ℝ, 1 ≤ X →
      (E.fejerRamp α X).re ≤ C_U * X * Real.log (2 + |α|)) ∧
    E.primePowSum =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) ∧
    E.primeSum =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) ∧
    (∀ K : Set ℂ, K ⊆ HalfPlaneGt ((1 : ℝ) / 2) → IsCompact K →
      TendstoUniformlyOn E.logEulerPartial E.logEulerLimit atTop K) ∧
    DifferentiableOn ℂ E.logEulerLimit (HalfPlaneGt ((1 : ℝ) / 2)) := by
  sorry

theorem theorem_2_2_many_interval_profile_application (M : ManyIntervalProfileContext) :
    (∃ C_U : ℝ, 0 ≤ C_U ∧ ∀ α : ℝ, ∀ X : ℝ, 1 ≤ X →
      (M.fejerRamp α X).re ≤ C_U * X * Real.log (2 + |α|)) ∧
    M.primePowSum =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) ∧
    M.primeSum =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) ∧
    (∀ K : Set ℂ, K ⊆ HalfPlaneGt ((1 : ℝ) / 2) → IsCompact K →
      TendstoUniformlyOn M.logEulerPartial M.logEulerLimit atTop K) ∧
    DifferentiableOn ℂ M.logEulerLimit (HalfPlaneGt ((1 : ℝ) / 2)) := by
  sorry

theorem corollary_2_3_frobenius_and_orbit_split
    (F : FrobeniusReciprocityContext) (D : InducedOrbitData) (m : ℕ) :
    ((∀ v : F.V_W, (∀ s : F.HD, F.actW s v = v) → v = 0) →
      ∀ f : F.IndVec, (∀ g x : F.H, f.1 (g⁻¹ * x) = f.1 x) → f.1 = 0) ∧
    D.inducedTrace m =
      (D.fixedDimW : ℂ) * (∑ v : Fin D.numOrbits,
        if D.orbitLen v ∣ m then (D.orbitLen v : ℂ) else 0) +
      D.inducedTracePerp m ∧
    (D.fixedDimW = 0 → D.inducedTrace m = D.inducedTracePerp m) := by
  sorry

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
  sorry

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
  sorry

theorem lemma_3_1_rm_plane_dichotomy (I : RMPlaneDichotomyInput) :
    Xor I.isStronglyIrredSL2 I.isCMWithCommonSign := by
  sorry

theorem lemma_3_1_open_subgroup_quadratic_twist
    {Γ : Type*} [Group Γ] (P : OpenSubgroupTwistContext Γ) :
    ∃ δ : Γ → ℂ,
      (∀ g : Γ, P.ρ₂ g = δ g • P.ρ₁ g) ∧
      (∀ g : Γ, δ g ^ 2 = 1) ∧
      (∀ g h : Γ, δ (g * h) = δ g * δ h) := by
  sorry

theorem lemma_3_2_sym4_invariant_in_nsu2 (ζ : ℂ) :
    sym4X2Y2 ≠ 0 ∧
    sym4DiagAct ζ sym4X2Y2 = sym4X2Y2 ∧
    sym4AntiDiagAct ζ sym4X2Y2 = sym4X2Y2 := by
  sorry

theorem lemma_3_2_connected_kernel (K : ConnectedKernelContext) :
    (∀ i : Fin K.r, K.compactImageFullSU2 i) ∧
    K.compactDerivedIsFullProd ∧
    (∀ n : Fin K.c → ℤ, K.annMeasured n ↔ K.resT n = 0) := by
  sorry

theorem lemma_3_2_monodromy_su2_and_torus_application (M : MonodromyImageAndTorusContext) :
    (∀ i : Fin M.r, M.cls i = .fullSU2) ∧
    (∀ n : Fin M.c → ℤ, M.annMeasured n ↔ M.resT n = 0) := by
  sorry

theorem lemma_3_3_sign_grouped_lift (S : SignGroupedTorusContext) (lam : S.X) :
    ∃ n' : Fin S.c → ℤ, S.q n' = lam ∧
      (∀ i : Fin S.c, n' i ≠ 0 → ∀ g ∈ S.stabilizer lam, S.ε i g = 1) ∧
      (∀ eK eH : Fin S.c → ℂ,
        (∀ i : Fin S.c, (∀ g ∈ S.stabilizer lam, S.ε i g = 1) → eK i = eH i) →
        monomialCharacter n' eK = monomialCharacter n' eH) := by
  sorry

theorem clifford_orbit_power_trace_match {Place : Type} (C : CliffordOrbitContext Place) :
    (∀ v : Place, ∀ j : ℕ, 1 ≤ j → C.traceH v j = C.traceK v j) ∧
    (∀ o v y, C.fixedCoset o v 1 y → ∀ j : ℕ, 1 ≤ j → C.fixedCoset o v j y) ∧
    (∀ o v y, C.fixedCoset o v (C.firstReturnPeriod o v y) y) ∧
    (∀ o v y,
      Matrix.trace (orbitMatrixProd (C.stepK o v) (C.frobLabel v) (C.firstReturnPeriod o v y)
        (C.frobLabel v • y)) =
      Matrix.trace (orbitMatrixProd (C.stepK o v) (C.frobLabel v) (C.firstReturnPeriod o v y) y)) ∧
    C.invDimH = C.invDimK := by
  sorry

theorem theorem_3_4_double_cover_parity (D : DoubleCoverWeightContext) :
    (Odd D.w → ∀ v : D.V, D.centralAct v = v → v = 0) ∧
    (Odd D.w → expectedInvDim D.w D.evenInvDim = 0) ∧
    (Even D.w → expectedInvDim D.w D.evenInvDim = D.evenInvDim) := by
  sorry

theorem theorem_3_4_pure_tensor_comparison (C : PureTensorComparisonContext) :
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
  sorry

theorem theorem_3_4_global_clifford_representation_application
    (G : GlobalCliffordRepContext) :
    ∃ (d : ℕ) (P_H : UnitaryMatrixRep G.H_D d),
      (∀ (v : G.C.complementField.Place) (j : ℕ), 1 ≤ j →
        Matrix.trace (P_H.ρ ((G.retH v) ^ j)) = G.C.clifford.traceH v j ∧
        G.C.clifford.traceH v j = G.C.clifford.traceK v j ∧
        G.C.clifford.traceK v j =
          LinearMap.trace ℂ G.C.M_space (G.C.actM (G.C.frobElemM v ^ j))) ∧
      (∀ (v : G.C.complementField.Place) (h₀ : G.H_D) (j : ℕ), 1 ≤ j →
        Matrix.trace (P_H.ρ (G.retHConj v h₀ ^ j)) =
          Matrix.trace (P_H.ρ ((G.retH v) ^ j))) ∧
      Module.finrank ℂ P_H.fixedSubspace = G.C.clifford.invDimH ∧
      G.C.clifford.invDimH = expectedInvDim G.C.parity.w G.C.parity.evenInvDim ∧
      IsCompl P_H.fixedSubspace P_H.fixedOrthComplement ∧
      (∀ w ∈ P_H.fixedOrthComplement, (∀ g : G.H_D, P_H.ρ g *ᵥ w = w) → w = 0) ∧
      (∀ (v : G.C.complementField.Place) (j : ℕ), 1 ≤ j →
        LinearMap.trace ℂ P_H.fixedOrthComplement (P_H.fixedOrthMap ((G.retH v) ^ j)) =
          G.C.complementField.bD v j) := by
  sorry

theorem theorem_3_5_cocycle_coboundary
    {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℝ V]
    (C : FiniteGroupCocycle G V) :
    ∃ b : V, ∀ g : G, C.c g = b - C.act g b := by
  sorry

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
  sorry

theorem theorem_3_5_pushforward_forms (P : FormPushforwardContext) :
    P.pushforwardHaarC 1 = (P.base.muC : ℂ) ∧
    (P.base.C.Nonempty → ∀ f : C(P.G', ℂ), IsClassFunction f →
      Tendsto (fun x : ℝ => P.formCharSumC f x / (P.base.piDC x : ℂ)) atTop
        (nhds (P.pushforwardHaarC f / (P.base.muC : ℂ)))) := by
  sorry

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
      (φ : A.K →* G') (hCont : Continuous φ) (hSurj : Function.Surjective φ),
      A.haarK (A.indicatorCont * (1 : C(G', ℂ)).comp ⟨φ, hCont⟩) = (A.muC : ℂ) ∧
      (A.C.Nonempty → ∀ f : C(G', ℂ), IsClassFunction f →
        Tendsto (fun x : ℝ =>
          (∑ v ∈ (A.samples x).filter (fun v => A.projQ (A.frobK v) ∈ A.C),
            f (φ (A.frobK v))) / (A.piDC x : ℂ))
          atTop (nhds (A.haarK (A.indicatorCont * f.comp ⟨φ, hCont⟩) / (A.muC : ℂ))))) := by
  sorry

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
  sorry

theorem theorem_3_6_sl2_invariants_unconditional (m : ℕ) :
    Nat.card (NoncrossingPairing m) = sl2InvMultiplicity m ∧
    Module.finrank ℚ (sl2TensorInvSubspace m) = sl2InvMultiplicity m ∧
    Submodule.span ℚ (Set.range (fun P : NoncrossingPairing m => P.altTensor)) =
      sl2TensorInvSubspace m := by
  sorry

theorem theorem_3_6_labeled_copy_and_basechange_application
    (D : LabeledCopyDescentContext) :
    (∀ (q : ℕ) (ι : D.nonCMIdx q) (P : NoncrossingPairing q),
      ∃ ys : Fin q → D.A, (∀ k : Fin q, ys k ∈ D.deg2Lefschetz) ∧
        D.toLabeledCopyRealizationContext.cupTensor q (D.gen q ι) P.altTensor =
          (List.ofFn ys).prod) ∧
    D.AlgY (2 * D.j) = ⊤ ∧
    D.rationalCycleSubspace = D.tateSubspace ∧
    (∀ (K : Type) [Field K] [Algebra ℚ K],
      Module.finrank K (TensorProduct ℚ K D.rationalCycleSubspace) =
        Module.finrank ℚ D.tateSubspace) := by
  sorry

theorem theorem_3_6_isogeny_galois_descent (C : IsogenyGaloisDescentContext) :
    (∀ a : Fin (2 * C.j + 1), Odd (a : ℕ) → C.kunnethTerm a = ⊥) ∧
    C.AlgY_top = ⊤ ∧
    (∀ v : C.V_X, C.galoisAvg v ∈ C.tateSubspace) ∧
    (∀ v ∈ C.AlgY_top.map C.pull, C.galoisAvg v ∈ C.rationalCycleSubspace) ∧
    (∀ v ∈ C.tateSubspace, ∃ w ∈ C.AlgY_top.map C.pull, C.galoisAvg w = v) ∧
    (C.AlgY_top.map C.pull).map C.galoisAvgLinear = C.rationalCycleSubspace ∧
    C.rationalCycleSubspace = C.tateSubspace ∧
    Module.finrank ℚ C.rationalCycleSubspace = Module.finrank ℚ C.tateSubspace := by
  sorry

theorem theorem_3_6_strong_tate
    (A : StrongTateAnalyticContext) (C : IsogenyGaloisDescentContext)
    (hMatchJ : A.j = C.j)
    (hMatchDim : A.comp.parity.evenInvDim = Module.finrank ℚ C.tateSubspace) :
    meromorphicOrderAt A.comp.continuedL 1 = -(Module.finrank ℚ C.tateSubspace : ℤ) ∧
    Module.finrank ℚ C.tateSubspace = Module.finrank ℚ C.rationalCycleSubspace ∧
    C.rationalCycleSubspace = C.tateSubspace := by
  sorry

theorem remark_4_2_explicit_poles (P : PairRepresentationData) :
    P.invariantDim = remark42Formula P ∧
    (Even P.scope.m → P.twistHomSubspace = P.tauFixedSubspace ∧ P.twistHomDim = P.tauFixedDim) ∧
    (Odd (P.scope.weight : ℤ) → P.invariantDim = 0) := by
  sorry

theorem remark_4_2_sl2_pairing_dim_application (m n : ℕ) (P : PairRepresentationData) :
    Module.finrank ℂ (sl2DiagInvSubspace m n) = (if m = n then 1 else 0) ∧
    Module.finrank ℂ (sl2ProdInvSubspace m n) = (if m = 0 ∧ n = 0 then 1 else 0) ∧
    (if P.isQuadTwist then
      Module.finrank ℂ (sl2DiagInvSubspace P.scope.m P.scope.n)
     else
      Module.finrank ℂ (sl2ProdInvSubspace P.scope.m P.scope.n)) =
      P.connectedPairingDim := by
  sorry

theorem lemma_4_3_simultaneous_automorphy (S : SimultaneousAutomorphyContext) :
    S.subField S.fieldP S.fieldH' ∧
    S.sigOf S.fieldH' = .cm ∧
    S.isGaloisOverQ S.fieldH' ∧
    S.unramifiedIn S.p₁ S.fieldH' ∧
    S.unramifiedIn S.p₂ S.fieldH' ∧
    S.splitsInBNor S.p₁ ∧
    S.splitsInBNor S.p₂ ∧
    (∀ K, S.subField S.fieldF K → S.subField K S.fieldH' → S.isSolvableBelow K →
      S.hasCuspidalRealization K) := by
  sorry

theorem theorem_4_1_brauer_local_sign (f r : ℕ) (hf : 1 ≤ f) :
    ((-1 : ℂ) ^ ((f - 1) * r)) * ((-1 : ℂ) ^ (f * r)) = (-1 : ℂ) ^ r := by
  sorry

theorem theorem_4_1_laplace_linear_moment (z : ℝ) (hz : 0 < z) :
    z ^ 2 * ∫ X in Set.Ioi (0 : ℝ), Real.exp (-z * X) * X = 1 := by
  sorry

theorem theorem_4_1_abel_laplace_pole_exclusion (A : AbelLaplaceContext) :
    (0 : WithTop ℤ) ≤ meromorphicOrderAt A.C ((1 : ℂ) / 2 + (A.α : ℂ) * Complex.I) := by
  sorry

theorem theorem_4_1_hadamard_boundary_nonvanishing (x : ℝ) (H : HadamardBoundaryContext) :
    0 ≤ 3 + 4 * Real.cos x + Real.cos (2 * x) ∧
    H.ζ (1 + (H.t : ℂ) * Complex.I) ≠ 0 := by
  sorry

theorem theorem_4_1_completed_grh (C : CompletedLFunctionContext) :
    (Module.finrank ℂ C.rep.V_tau : ℂ) =
      ∑ b : Fin C.brauer.numFactors,
        (C.brauer.d b : ℂ) *
          ((Fintype.card C.brauer.GalH' : ℂ) / (Fintype.card (C.brauer.subJ b) : ℂ)) ∧
    MeromorphicOn C.brauer.Λ Set.univ ∧
    HolomorphicUnitOn C.brauer.ε Set.univ ∧
    (∀ u : ℂ, C.brauer.Λ u = C.brauer.ε u * C.brauer.Λ_dual (1 - u)) ∧
    Differentiable ℂ C.continuedQuotient ∧
    (∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 → C.continuedQuotient u ≠ 0) ∧
    (∀ u : ℂ, C.brauer.Λ =ᶠ[nhdsWithin u {u}ᶜ]
      fun z => C.continuedQuotient z * (C.Λ_F z) ^ C.rep.invariantDim) ∧
    meromorphicOrderAt C.brauer.Λ 0 = -(C.rep.invariantDim : ℤ) ∧
    meromorphicOrderAt C.brauer.Λ 1 = -(C.rep.invariantDim : ℤ) ∧
    (∀ u : ℂ, u ≠ 0 → u ≠ 1 → (0 : WithTop ℤ) ≤ meromorphicOrderAt C.brauer.Λ u) ∧
    (∀ u : ℂ, (0 : WithTop ℤ) < meromorphicOrderAt C.brauer.Λ u → u.re = (1 : ℝ) / 2) ∧
    (∀ s : ℂ,
      (0 : WithTop ℤ) < meromorphicOrderAt
        (fun z => C.brauer.Λ (z - (C.rep.scope.weight : ℂ) / 2)) s →
      s.re = ((C.rep.scope.weight : ℝ) + 1) / 2) := by
  sorry

theorem theorem_4_1_brauer_complement_transfer_application
    (B : BrauerComplementTransferContext) :
    let S := B.cmField.toSimultaneousAutomorphyContext
    (∀ (L z α : ℝ) (c : ℂ), 0 < L → 0 < z →
      z ^ 2 * ∫ X in Set.Ioi (0 : ℝ),
        Real.exp (-z * X) *
          (if L < X then
            (((X - L) * L : ℝ) : ℂ) * c *
              Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (L : ℂ))
          else 0).re =
      ((L : ℂ) * c *
        Complex.exp (-((1 : ℂ) / 2 + (z : ℂ) + (α : ℂ) * Complex.I) * (L : ℂ))).re) ∧
    (S.subField S.fieldP S.fieldH' ∧ B.cmField.subField B.cmField.fieldB_nor S.fieldH' ∧
      S.sigOf S.fieldH' = .cm ∧ S.isGaloisOverQ S.fieldH' ∧
      S.unramifiedIn S.p₁ S.fieldH' ∧ S.unramifiedIn S.p₂ S.fieldH' ∧
      S.splitsInBNor S.p₁ ∧ S.splitsInBNor S.p₂ ∧
      ∀ K, S.subField S.fieldF K → S.subField K S.fieldH' → S.isSolvableBelow K →
        S.hasCuspidalRealization K) ∧
    (Module.finrank ℂ B.rep.V_tau : ℂ) =
      ∑ b : Fin B.brauer.numFactors,
        (B.brauer.d b : ℂ) *
          ((Fintype.card B.brauer.GalH' : ℂ) / (Fintype.card (B.brauer.subJ b) : ℂ)) ∧
    MeromorphicOn B.brauer.Λ Set.univ ∧
    HolomorphicUnitOn B.brauer.ε Set.univ ∧
    (∀ u : ℂ, B.brauer.Λ u = B.brauer.ε u * B.brauer.Λ_dual (1 - u)) ∧
    Differentiable ℂ B.continuedQuotient ∧
    (∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 → B.continuedQuotient u ≠ 0) ∧
    (∀ u : ℂ, B.brauer.Λ =ᶠ[nhdsWithin u {u}ᶜ]
      fun z => B.continuedQuotient z * (B.Λ_F z) ^ B.rep.invariantDim) ∧
    meromorphicOrderAt B.brauer.Λ 0 = -(B.rep.invariantDim : ℤ) ∧
    meromorphicOrderAt B.brauer.Λ 1 = -(B.rep.invariantDim : ℤ) ∧
    (∀ u : ℂ, u ≠ 0 → u ≠ 1 → (0 : WithTop ℤ) ≤ meromorphicOrderAt B.brauer.Λ u) ∧
    (∀ u : ℂ, (0 : WithTop ℤ) < meromorphicOrderAt B.brauer.Λ u → u.re = (1 : ℝ) / 2) ∧
    (∀ s : ℂ,
      (0 : WithTop ℤ) < meromorphicOrderAt
        (fun z => B.brauer.Λ (z - (B.rep.scope.weight : ℂ) / 2)) s →
      s.re = ((B.rep.scope.weight : ℝ) + 1) / 2) := by
  sorry

theorem non_vacuity_stress_witnesses :
    (∃ (M : MarkedRestrictionCrossing (Multiplicative (ZMod 2)) Unit (Multiplicative (ZMod 2)) 1),
      M.r () ≠ 1) ∧
    (∃ M : MeasurementGroupContext, 2 ≤ Fintype.card M.G ∧ 2 ≤ M.residueDeg) ∧
    (∃ E : PrimeEstimateContext, E.d = 1 ∧ E.b 2 1 = 0 ∧ E.b 2 2 = 1) ∧
    (∃ S : SignGroupedTorusContext, 2 ≤ S.c ∧ ∃ i g, S.ε i g ≠ 1) ∧
    (∃ J₁ J₂ : JointSatoTateContext,
      (∃ f : C(J₁.K, ℂ), J₁.haarIntegral f ≠ 0) ∧ 0 < J₁.muC ∧ J₁.muC < 1 ∧
      J₂.C = ∅ ∧ J₂.muC = 0 ∧ ∀ f : C(J₂.K, ℂ), J₂.haarIntegral f = 0) ∧
    (∃ C : IsogenyGaloisDescentContext,
      C.j = 1 ∧
      Module.finrank ℚ (C.H_Y 0) = 1 ∧
      C.kunnethTerm ⟨0, Nat.zero_lt_succ _⟩ = ⊥ ∧
      Module.finrank ℚ (C.AlgY_top.map C.pull) = 3 ∧
      Module.finrank ℚ C.rationalCycleSubspace = 2) ∧
    (∃ P : PairRepresentationData,
      P.scope.m = 1 ∧ P.scope.n = 1 ∧ P.isQuadTwist ∧
      (∃ g' : P.GalP', P.resP g' = 1 ∧ P.δ g' ≠ 1) ∧
      P.tauFixedDim = 1 ∧ P.invariantDim = 0) ∧
    (∃ P : PureTensorComparisonContext, P.parity.w = -1) ∧
    (∃ C : CompletedLFunctionContext,
      C.rep.scope.m = 0 ∧ C.rep.scope.n = 0 ∧
      C.rep.scope.factor₁ = none ∧ C.rep.scope.factor₂ = none ∧
      C.rep.invariantDim = 1 ∧ C.ε_F 2 ≠ 1 ∧
      (0 : WithTop ℤ) < meromorphicOrderAt C.Λ_F ((1 : ℂ) / 2) ∧
      C.continuedQuotient ((1 : ℂ) / 2) = 1) ∧
    (∃ C : CompletedLFunctionContext,
      C.rep.scope.m = 2 ∧ C.rep.scope.n = 2 ∧ C.rep.invariantDim = 1 ∧
      ∃ b, C.brauer.d b < 0 ∧ C.brauer.factor b 2 ≠ C.brauer.factor b 3) := by
  sorry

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
  sorry

theorem proposition_2_1_special_fibre_centralizer_eq (S : SpecialFibreCentralizerData) :
    Module.finrank ℚ S.C_ret ≤ 2 * S.d_E ∧ S.M_sub = ⊤ := by
  sorry

theorem proposition_2_1_sl2_conjugate_of_trace_eq
    (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hDetEq : A.det = B.det) (hTrEq : Matrix.trace A = Matrix.trace B)
    (hDiagA : ∃ (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (α₁ α₂ : ℂ),
      A = (P : Matrix (Fin 2) (Fin 2) ℂ) * diag2 α₁ α₂ * P.inv)
    (hDiagB : ∃ (Q : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (β₁ β₂ : ℂ),
      B = (Q : Matrix (Fin 2) (Fin 2) ℂ) * diag2 β₁ β₂ * Q.inv) :
    ∃ C : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      A = (C : Matrix (Fin 2) (Fin 2) ℂ) * B * C.inv := by
  sorry

theorem proposition_2_1_marked_clifford_transport_bridge {Place : Type}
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
        (Function.minimalPeriod (fun q : T.signTorus.GD ⧸ T.stab o => T.frobLabel v • q) y) y) := by
  sorry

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
  sorry

theorem corollary_2_3_hInducedOrbit_bridge (D : InducedFieldOrbitBridgeData) :
    ∃ U : UnitaryMatrixRep D.H (D.idx * D.d),
      (∀ h : D.H, U.ρ h = inducedBlockMatrix D.H_D D.cosetEquiv D.W h) ∧
      U.fixedSubspace = ⊥ ∧
      ∀ p : ℕ, Nat.Prime p → D.isRetainedPrime p → ∀ m : ℕ, 1 ≤ m →
        (∑ h ∈ D.supp p, (D.prob p h : ℂ) * Matrix.trace (U.ρ (h ^ m))) =
        ∑ v ∈ D.placesAbove p,
          if D.resDeg v ∣ m then (D.resDeg v : ℂ) * D.bD v (m / D.resDeg v) else 0 := by
  sorry

theorem lemma_3_1_hodge_plane_classification_bridge (H : HodgeRMPlaneContext)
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
  sorry

theorem lemma_3_2_trace_square_density_bridge (Z : TraceSquareZariskiContext) :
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
  sorry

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
  sorry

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
  sorry

theorem theorem_4_1_pairing_line_and_brauer_local_bridge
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
  sorry

theorem theorem_3_5_twisted_form_and_pushforward_bridge (A : AllRepJointSatoTateContext) :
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
  sorry

theorem theorem_3_6_kunneth_invariant_span_bridge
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
  sorry

end RMSatoTate.Paper
