-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import RMSatoTate.Defs.Analytic
public import RMSatoTate.Defs.Core
public import RMSatoTate.Defs.Scope

/-!
# Synthetic Non-Vacuity Stress Witnesses

Ten separate synthetic consistency witnesses (proved as individual existentials in
`non_vacuity_stress_witnesses_proof`, NOT a simultaneous or arithmetic family, and covering only
selected context structures in `RMSatoTate.Defs`, with `isRetainedPrime := fun _ => False` — no
retained primes — in the prime/field helpers and with both completion witnesses inhabiting only the
weaker `CompletedLFunctionContext`, not `BrauerComplementTransferContext`):
1. Synthetic `MarkedRestrictionCrossing` (`a = 1` on `Multiplicative (ZMod 2)`, motivated by a
   completely split prime) with non-identity unit Frobenius `r () ≠ 1`.
2. Synthetic `MeasurementGroupContext` with `|G| = 2` and exact minimal period `residueDeg = 2`.
3. Synthetic fair `±1` `PrimeEstimateContext` (`d = 1`, `U^H = 0`, empty retained-prime set
   `isRetainedPrime := fun _ => False`) with `b 2 1 = 0` and `b 2 2 = 1` (impossible for any
   deterministic scalar).
4. Synthetic `SignGroupedTorusContext` with `c = 2` and nontrivial sign character `ε 1 ≠ 1`.
5. Synthetic `JointSatoTateContext` on the abstract discrete compact group `K = Q = ZMod 2`
   (empty retained-prime helpers) with a continuous class-function family whose complex linear span
   is uniformly dense (`CharIdx := Fin 2`) for both a proper nonempty condition (`C = {1}`, `haarIntegral 1 ≠ 0`,
   `muC = 1 / 2`) and the empty condition (`C = ∅`, `muC = 0`, `∀ f, haarIntegral f = 0`).
6. Synthetic graded `IsogenyGaloisDescentContext` at `j = 1` (toy `E²`-motivated model, not an
   algebraic variety) with `finrank ℚ (H_Y 0) = 1`, `kunnethTerm 0 = ⊥`, PROVED
   `finrank ℚ (sl2TensorInvSubspace q) ≤ 1` for `q ∈ {0, 1}`, and rank `3` descending to rank `2`.
7. Synthetic `PairRepresentationData` (motivated by Remark 4.2's mixed-signature auxiliary `δ`
   nontrivial on `ker resP`, but using `GalP = Unit`, `GalP' = Multiplicative (ZMod 2)`, `resP = 1`,
   `δ = signCharZMod2`, and `baseSignature = twistSignature = .totallyReal` — supplying no actual
   `ℚ(√5)` or mixed-signature number field) with `m = n = 1`, `tauFixedDim = 1`, `invariantDim = 0`.
8. Synthetic `PureTensorComparisonContext` at negative odd weight `w = -1` (empty retained-prime
   helper).
9. Synthetic meromorphic model for the weaker `CompletedLFunctionContext` (not
   `BrauerComplementTransferContext`, with empty retained-prime helper) for `m = n = 0`
   (`factor₁ = none`, `factor₂ = none`, `e = 1`) with `ε_F 2 ≠ 1`,
   `(0 : WithTop ℤ) < meromorphicOrderAt Λ_F (1 / 2)`, and `continuedQuotient (1 / 2) = 1`.
10. Synthetic meromorphic model for the weaker `CompletedLFunctionContext` (not
    `BrauerComplementTransferContext`, with empty retained-prime helper) for `m = n = 2` (`e = 1`),
    matching `D = F` field ID + signature metadata, `weight = 4`, `toyRMFactor ∈ comp.scope.factors`,
    a synthetic fixed-field record on `GalH' = ZMod 2`, and a non-constant factor with `d 1 = -1 < 0`.
-/

public section

open scoped BigOperators Topology
open Filter MeasureTheory Set
open RMSatoTate.Defs

namespace RMSatoTate.Proofs

/-! ### Helper: discrete compact topology on Multiplicative (ZMod 2) and sign character -/

private def signCharZMod2 : Multiplicative (ZMod 2) →* ℤˣ where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    change (if Multiplicative.toAdd a + Multiplicative.toAdd b = 0 then (1 : ℤˣ) else -1) =
      (if Multiplicative.toAdd a = 0 then 1 else -1) * (if Multiplicative.toAdd b = 0 then 1 else -1)
    generalize Multiplicative.toAdd a = x
    generalize Multiplicative.toAdd b = y
    fin_cases x <;> fin_cases y <;> decide

private lemma zmod2_one_ne : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by
  intro h
  have := congrArg Multiplicative.toAdd h
  simp at this

private lemma zmod2_conj (g k : Multiplicative (ZMod 2)) : g * k * g⁻¹ = k := by
  apply Multiplicative.toAdd.injective
  simp

private local instance instTopZMod2 : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥

private local instance instDiscZMod2 : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩

private local instance instCompactZMod2 : CompactSpace (Multiplicative (ZMod 2)) :=
  Finite.compactSpace

private local instance instTopGroupZMod2 : IsTopologicalGroup (Multiplicative (ZMod 2)) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-! ### Helper: zero-trace PrimeEstimateContext and FieldPrimeContext -/

private lemma retainedPrimesLe_false (N : ℕ) :
    retainedPrimesLe (fun _ => False) N = ∅ := by
  ext p; simp [retainedPrimesLe]

private lemma canonicalPrimePowSum_false (b : ℕ → ℕ → ℂ) :
    canonicalPrimePowSum (fun _ => False) b = 0 := by
  funext x; simp [canonicalPrimePowSum, retainedPrimesLe_false]

private lemma canonicalHigherPowSum_false (b : ℕ → ℕ → ℂ) :
    canonicalHigherPowSum (fun _ => False) b = 0 := by
  funext x; simp [canonicalHigherPowSum, retainedPrimesLe_false]

private lemma canonicalPrimeSum_false (b : ℕ → ℕ → ℂ) :
    canonicalPrimeSum (fun _ => False) b = 0 := by
  funext x; simp [canonicalPrimeSum, retainedPrimesLe_false]

private noncomputable def zeroPrimeEstimate : PrimeEstimateContext where
  isRetainedPrime := fun _ => False
  H := Unit
  d := 0
  U :=
    { ρ := 1
      hUnitary := fun _ => by ext i; exact Fin.elim0 i }
  hNoInv := by
    ext v
    simp only [Submodule.mem_bot]
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro hv; rw [hv]; exact Submodule.zero_mem _
  supp := fun _ => {()}
  prob := fun _ _ => 1
  hProbNonneg := fun _ _ => by norm_num
  hProbSum := fun _ => by simp
  eps := 1
  hEpsPos := by norm_num
  Profile := Bool
  submod :=
    { cost := fun _ => 0
      hNonneg := fun _ => le_refl 0
      hBot := rfl
      hSubmod := fun _ _ => by norm_num }
  numSlots := fun _ _ => 0
  profileP := fun _ _ => false
  slotJ := fun _ _ => Fin.elim0
  hSlotDisj := fun _ _ i => Fin.elim0 i
  profileR := fun _ _ => 0
  profileMassMoment := fun _ _ => 0
  profileR0 := fun _ _ => 0
  profileLin := fun _ _ => 0
  hAreaIneq := fun _ _ _ => by simp
  hQuadExpand := fun _ _ _ => by simp [canonicalFejerRamp, retainedPrimesLe_false]
  hLinZero := fun _ _ _ _ => rfl
  C_scalar := 0
  hScalarNonneg := le_refl 0
  hScalarRect := fun _ _ _ => by norm_num
  C_cost := 0
  hCostNonneg := le_refl 0
  hProfilePlusSlotsCost := fun _ _ _ => by simp
  hFourierExtract := fun _ => by
    rw [canonicalPrimePowSum_false]
    exact Asymptotics.isBigO_zero _ atTop
  hChebyshevHigher := by
    rw [canonicalHigherPowSum_false]
    exact Asymptotics.isBigO_zero _ atTop
  logEulerLimit := fun _ => 0
  hPartialSummation := fun _ => by
    refine ⟨by rw [canonicalPrimeSum_false]; exact Asymptotics.isBigO_zero _ atTop, ?_,
      differentiableOn_const 0⟩
    intro K _ _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Filter.Eventually.of_forall fun _ _ _ => by simpa [canonicalLogEulerPartial, retainedPrimesLe_false] using hε

private noncomputable def zeroFieldPrime : FieldPrimeContext where
  degD := 1
  hDegPos := le_refl 1
  induced := zeroPrimeEstimate
  Place := PUnit.{1}
  ratPrime := fun _ => 2
  resDeg := fun _ => 1
  hResDegPos := fun _ => le_refl 1
  placesAbove := fun _ => ∅
  hPlacesRatPrime := fun _ _ h => absurd h (Finset.notMem_empty _)
  hPlacesCard := fun _ => by simp
  bD := fun _ _ => 0
  traceBound := 0
  hTraceBoundNonneg := le_refl 0
  hTraceBound := fun _ _ => by simp
  hInducedOrbit := fun _ _ hRet _ _ => False.elim hRet
  hPlaceHigherBound := by
    simpa using (Asymptotics.isBigO_zero (fun x : ℝ => ((1 : ℕ) : ℝ) * Real.sqrt x) atTop)
  hPlacePartialSum := fun _ => by
    simpa using (Asymptotics.isBigO_zero (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) atTop)
  deletedLogLimit := fun _ _ => 0
  hDeletedLogLimit := fun _ => by
    refine ⟨fun K _ _ => ?_, differentiableOn_const 0⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Filter.Eventually.of_forall fun _ _ _ => by simpa using hε

/-! ### Witness 1: Split prime non-identity crossing (fixed a = 1) -/

private def witnessSplitCrossing :
    MarkedRestrictionCrossing (Multiplicative (ZMod 2)) Unit (Multiplicative (ZMod 2)) 1 where
  γ := fun t _ _ => (Multiplicative.ofAdd (1 : ZMod 2)) ^ t
  u := fun _ _ => 1
  r := fun _ => Multiplicative.ofAdd (1 : ZMod 2)
  r1 := fun _ _ => Multiplicative.ofAdd (1 : ZMod 2)
  hNaturality := fun _ _ => by simp
  hPhaseTransport := fun t _ _ => by rw [pow_succ]

/-! ### Witness 2: Nontrivial MeasurementGroupContext with residueDeg = 2 -/

private def witnessMeasurement : MeasurementGroupContext where
  baseSignature := .mixedSignature
  G := Multiplicative (ZMod 2)
  GD := ⊥
  H := Multiplicative (ZMod 2)
  π := MonoidHom.id _
  hChebotarev := fun g => ⟨1, by simp⟩
  h_p := Multiplicative.ofAdd (1 : ZMod 2)
  x := 1
  tx := 1
  hLift := rfl

private lemma witnessMeasurement_card : 2 ≤ Fintype.card witnessMeasurement.G := by
  change 2 ≤ Fintype.card (Multiplicative (ZMod 2))
  simp [Fintype.card_multiplicative]

private lemma witnessMeasurement_residueDeg : 2 ≤ witnessMeasurement.residueDeg := by
  let f : witnessMeasurement.G ⧸ witnessMeasurement.GD →
      witnessMeasurement.G ⧸ witnessMeasurement.GD :=
    fun q => witnessMeasurement.π witnessMeasurement.h_p • q
  let q0 : witnessMeasurement.G ⧸ witnessMeasurement.GD := QuotientGroup.mk witnessMeasurement.x
  have hNe : f q0 ≠ q0 := by
    intro hEq
    have h1 : (QuotientGroup.mk (witnessMeasurement.π witnessMeasurement.h_p * witnessMeasurement.x) :
        witnessMeasurement.G ⧸ witnessMeasurement.GD) = QuotientGroup.mk witnessMeasurement.x := hEq
    have h2 := QuotientGroup.eq.mp h1
    have hMem : witnessMeasurement.x⁻¹ * (witnessMeasurement.π witnessMeasurement.h_p * witnessMeasurement.x) ∈
        witnessMeasurement.GD := by
      simpa [mul_assoc] using (Subgroup.inv_mem_iff witnessMeasurement.GD).mp h2
    change (1 : Multiplicative (ZMod 2))⁻¹ * (Multiplicative.ofAdd (1 : ZMod 2) * 1) = 1 at hMem
    simp only [inv_one, one_mul, mul_one] at hMem
    exact one_ne_zero (Multiplicative.ofAdd.injective hMem)
  have hPer2 : Function.IsPeriodicPt f 2 q0 := by
    show f (f q0) = q0
    change QuotientGroup.mk (Multiplicative.ofAdd (1 : ZMod 2) *
      (Multiplicative.ofAdd (1 : ZMod 2) * (1 : Multiplicative (ZMod 2)))) =
      QuotientGroup.mk (1 : Multiplicative (ZMod 2))
    rfl
  have hPos : 0 < Function.minimalPeriod f q0 :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨2, by norm_num, hPer2⟩
  have hNe1 : Function.minimalPeriod f q0 ≠ 1 := by
    intro h1
    have hp : Function.IsPeriodicPt f 1 q0 := by
      rw [← h1]; exact Function.isPeriodicPt_minimalPeriod f q0
    exact hNe (by simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hp)
  show 2 ≤ Function.minimalPeriod f q0
  omega

/-! ### Witness 3: Non-deterministic fair ±1 PrimeEstimateContext (d = 1, b 2 1 = 0, b 2 2 = 1) -/

private def signUnitaryRep : UnitaryMatrixRep (Multiplicative (ZMod 2)) 1 where
  ρ :=
    { toFun := fun g => Matrix.of fun _ _ => ((signCharZMod2 g : ℤ) : ℂ)
      map_one' := by ext i j; fin_cases i; fin_cases j; simp [signCharZMod2]
      map_mul' := fun a b => by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, map_mul, Units.val_mul] }
  hUnitary := fun g => by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.one_apply_eq]
    rcases Int.units_eq_one_or (signCharZMod2 g) with h | h <;> simp [h]

private noncomputable def witnessFairSignPrime : PrimeEstimateContext where
  isRetainedPrime := fun _ => False
  H := Multiplicative (ZMod 2)
  d := 1
  U := signUnitaryRep
  hNoInv := by
    ext v
    simp only [Submodule.mem_bot]
    constructor
    · intro hv
      have h1 := congrFun (hv (Multiplicative.ofAdd (1 : ZMod 2))) 0
      simp only [signUnitaryRep, Matrix.mulVec, dotProduct, Fin.sum_univ_one, signCharZMod2] at h1
      have hNeg : -(v 0) = v 0 := by simpa using h1
      have h2 : (2 : ℂ) * v 0 = 0 := by linear_combination -hNeg
      have hv0 : v 0 = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
      funext i; fin_cases i; exact hv0
    · intro hv; rw [hv]; exact Submodule.zero_mem _
  supp := fun _ => {1, Multiplicative.ofAdd (1 : ZMod 2)}
  prob := fun _ _ => (1 : ℝ) / 2
  hProbNonneg := fun _ _ => by norm_num
  hProbSum := fun _ => by rw [Finset.sum_pair zmod2_one_ne]; norm_num
  eps := 1
  hEpsPos := by norm_num
  Profile := Bool
  submod :=
    { cost := fun _ => 0
      hNonneg := fun _ => le_refl 0
      hBot := rfl
      hSubmod := fun _ _ => by norm_num }
  numSlots := fun _ _ => 0
  profileP := fun _ _ => false
  slotJ := fun _ _ => Fin.elim0
  hSlotDisj := fun _ _ i => Fin.elim0 i
  profileR := fun _ _ => 0
  profileMassMoment := fun _ _ => 0
  profileR0 := fun _ _ => 0
  profileLin := fun _ _ => 0
  hAreaIneq := fun _ _ _ => by simp
  hQuadExpand := fun _ _ _ => by simp [canonicalFejerRamp, retainedPrimesLe_false]
  hLinZero := fun _ _ _ _ => rfl
  C_scalar := 0
  hScalarNonneg := le_refl 0
  hScalarRect := fun _ _ _ => by norm_num
  C_cost := 0
  hCostNonneg := le_refl 0
  hProfilePlusSlotsCost := fun _ _ _ => by simp
  hFourierExtract := fun _ => by
    rw [canonicalPrimePowSum_false]
    exact Asymptotics.isBigO_zero _ atTop
  hChebyshevHigher := by
    rw [canonicalHigherPowSum_false]
    exact Asymptotics.isBigO_zero _ atTop
  logEulerLimit := fun _ => 0
  hPartialSummation := fun _ => by
    refine ⟨by rw [canonicalPrimeSum_false]; exact Asymptotics.isBigO_zero _ atTop, ?_,
      differentiableOn_const 0⟩
    intro K _ _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Filter.Eventually.of_forall fun _ _ _ => by simpa [canonicalLogEulerPartial, retainedPrimesLe_false] using hε

private lemma witnessFairSignPrime_props :
    witnessFairSignPrime.d = 1 ∧
    witnessFairSignPrime.b 2 1 = 0 ∧
    witnessFairSignPrime.b 2 2 = 1 := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold PrimeEstimateContext.b
    change (∑ h ∈ ({1, Multiplicative.ofAdd (1 : ZMod 2)} : Finset (Multiplicative (ZMod 2))),
      (((1 : ℝ) / 2 : ℝ) : ℂ) * Matrix.trace (signUnitaryRep.ρ (h ^ 1))) = 0
    rw [Finset.sum_pair zmod2_one_ne]
    simp [signUnitaryRep, Matrix.trace, signCharZMod2]
  · unfold PrimeEstimateContext.b
    change (∑ h ∈ ({1, Multiplicative.ofAdd (1 : ZMod 2)} : Finset (Multiplicative (ZMod 2))),
      (((1 : ℝ) / 2 : ℝ) : ℂ) * Matrix.trace (signUnitaryRep.ρ (h ^ 2))) = 1
    rw [Finset.sum_pair zmod2_one_ne]
    have hSq : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
      rw [sq, ← ofAdd_add]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11]; exact ofAdd_zero
    rw [one_pow, hSq]
    simp only [signUnitaryRep, Matrix.trace, Matrix.diag, Fin.sum_univ_one, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.of_apply, signCharZMod2, toAdd_one, ↓reduceIte, Units.val_one,
      Int.cast_one, mul_one]
    push_cast; norm_num

/-! ### Witness 4: Nontrivial SignGroupedTorusContext -/

private def witnessSignTorus : SignGroupedTorusContext where
  GD := Multiplicative (ZMod 2)
  c := 2
  ε := fun i => if i = 0 then 1 else signCharZMod2
  X := ℤ × ℤ
  q :=
    { toFun := fun n => (n 0, n 1)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  hSurj := fun ⟨a, b⟩ => ⟨![a, b], rfl⟩
  act := fun g p => (p.1, (signCharZMod2 g : ℤ) * p.2)
  hActCompat := fun g n => by apply Prod.ext <;> simp

private lemma witnessSignTorus_props :
    2 ≤ witnessSignTorus.c ∧ ∃ i g, witnessSignTorus.ε i g ≠ 1 := by
  refine ⟨le_refl 2, ⟨1, by decide⟩, Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
  intro h
  have hVal : ((signCharZMod2 (Multiplicative.ofAdd (1 : ZMod 2)) : ℤˣ) : ℤ) = 1 := by
    change ((witnessSignTorus.ε ⟨1, by decide⟩ (Multiplicative.ofAdd (1 : ZMod 2)) : ℤˣ) : ℤ) = 1
    rw [h]; rfl
  simp [signCharZMod2] at hVal

/-! ### Witness 5: Compact left-invariant Haar JointSatoTateContext on Q = ZMod 2 -/

private lemma tendsto_sqrt_log_div_two_floor :
    Tendsto (fun x : ℝ => Real.sqrt x * Real.log (2 * x) / ((2 * (⌊x⌋₊ + 1) : ℕ) : ℝ))
      atTop (nhds 0) := by
  have hBound : ∀ᶠ x : ℝ in atTop,
      ‖Real.sqrt x * Real.log (2 * x) / ((2 * (⌊x⌋₊ + 1) : ℕ) : ℝ)‖ ≤
        (4 * Real.sqrt (Real.sqrt 2)) / Real.sqrt (Real.sqrt x) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hxPos : 0 < x := by linarith
    have h2xPos : 0 < 2 * x := by linarith
    have hLogNonneg : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
    have hDenGeX : x ≤ ((2 * (⌊x⌋₊ + 1) : ℕ) : ℝ) := by
      have hLt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      push_cast; linarith
    have hDenPos : (0 : ℝ) < ((2 * (⌊x⌋₊ + 1) : ℕ) : ℝ) := lt_of_lt_of_le hxPos hDenGeX
    have hyPos : 0 < Real.sqrt (Real.sqrt (2 * x)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h2xPos)
    have hy4 : (Real.sqrt (Real.sqrt (2 * x))) ^ 4 = 2 * x := by
      have h1 : (Real.sqrt (Real.sqrt (2 * x))) ^ 2 = Real.sqrt (2 * x) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      have h2 : (Real.sqrt (2 * x)) ^ 2 = 2 * x := Real.sq_sqrt h2xPos.le
      calc
        (Real.sqrt (Real.sqrt (2 * x))) ^ 4
            = ((Real.sqrt (Real.sqrt (2 * x))) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (2 * x)) ^ 2 := by rw [h1]
        _ = 2 * x := h2
    have hLogBound : Real.log (2 * x) ≤ 4 * Real.sqrt (Real.sqrt (2 * x)) := by
      have hSub : Real.log (Real.sqrt (Real.sqrt (2 * x))) ≤
          Real.sqrt (Real.sqrt (2 * x)) - 1 :=
        Real.log_le_sub_one_of_pos hyPos
      have hL4 : Real.log (2 * x) = 4 * Real.log (Real.sqrt (Real.sqrt (2 * x))) := by
        calc
          Real.log (2 * x) = Real.log ((Real.sqrt (Real.sqrt (2 * x))) ^ 4) := by rw [hy4]
          _ = 4 * Real.log (Real.sqrt (Real.sqrt (2 * x))) := by rw [Real.log_pow]; norm_num
      linarith
    have hNonneg : 0 ≤ Real.sqrt x * Real.log (2 * x) / ((2 * (⌊x⌋₊ + 1) : ℕ) : ℝ) :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg x) hLogNonneg) hDenPos.le
    rw [Real.norm_of_nonneg hNonneg]
    have hDivLe :
        Real.sqrt x * Real.log (2 * x) / ((2 * (⌊x⌋₊ + 1) : ℕ) : ℝ) ≤
          Real.sqrt x * Real.log (2 * x) / x :=
      div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg x) hLogNonneg) hxPos hDenGeX
    have hStep1 : Real.sqrt x * Real.log (2 * x) / x ≤
        Real.sqrt x * (4 * Real.sqrt (Real.sqrt (2 * x))) / x :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLogBound (Real.sqrt_nonneg x)) hxPos.le
    have hSplit : Real.sqrt (Real.sqrt (2 * x)) =
        Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt x) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (Real.sqrt_nonneg 2)]
    have hSqrtXPos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxPos
    have hQuadXPos : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hSqrtXPos
    have hEq : Real.sqrt x * (4 * Real.sqrt (Real.sqrt (2 * x))) / x =
        (4 * Real.sqrt (Real.sqrt 2)) / Real.sqrt (Real.sqrt x) := by
      rw [hSplit]
      have hxEq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hxPos.le).symm
      have hsqEq : Real.sqrt x = Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) :=
        (Real.mul_self_sqrt (Real.sqrt_nonneg x)).symm
      field_simp [hxPos.ne', hQuadXPos.ne']
      nlinarith [hxEq, hsqEq]
    exact le_trans hDivLe (hEq ▸ hStep1)
  have hQuadTendsto : Tendsto (fun x : ℝ => Real.sqrt (Real.sqrt x)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨(max b 0) ^ 4, fun x hx => ?_⟩
    have hb0 : 0 ≤ max b 0 := le_max_right b 0
    have h1 : (max b 0) ^ 2 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (sq_nonneg _) (le_trans (pow_nonneg hb0 4) hx)]
      calc
        ((max b 0) ^ 2) ^ 2 = (max b 0) ^ 4 := by ring
        _ ≤ x := hx
    have h2 : max b 0 ≤ Real.sqrt (Real.sqrt x) := by
      rw [Real.le_sqrt hb0 (Real.sqrt_nonneg x)]
      exact h1
    exact le_trans (le_max_left b 0) h2
  have hRHS : Tendsto (fun x : ℝ => (4 * Real.sqrt (Real.sqrt 2)) / Real.sqrt (Real.sqrt x))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hQuadTendsto
  exact squeeze_zero_norm' hBound hRHS

private noncomputable def haarZMod2Cont : C(Multiplicative (ZMod 2), ℂ) →ₗ[ℂ] ℂ where
  toFun f := (f 1 + f (Multiplicative.ofAdd (1 : ZMod 2))) / 2
  map_add' f g := by simp only [ContinuousMap.add_apply]; ring
  map_smul' r f := by simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma haarZMod2Cont_leftInv (g : Multiplicative (ZMod 2))
    (f : C(Multiplicative (ZMod 2), ℂ)) :
    haarZMod2Cont ⟨fun k => f (g * k), f.continuous.comp (continuous_const.mul continuous_id)⟩ =
      haarZMod2Cont f := by
  have hx : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by
    generalize Multiplicative.toAdd g = x_; fin_cases x_ <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hx with h0 | h1
  · have hg : g = 1 := Multiplicative.toAdd.injective (by simpa using h0)
    subst hg
    simp [haarZMod2Cont]
  · have hg : g = Multiplicative.ofAdd (1 : ZMod 2) :=
      Multiplicative.toAdd.injective (by simpa using h1)
    subst hg
    have hSq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      rw [← ofAdd_add]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11]; exact ofAdd_zero
    simp only [haarZMod2Cont, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, mul_one, hSq]
    ring

private lemma haarZMod2Cont_abs (f : C(Multiplicative (ZMod 2), ℂ)) :
    ‖haarZMod2Cont f‖ ≤
      (haarZMod2Cont ⟨fun k => (‖f k‖ : ℂ), Complex.continuous_ofReal.comp f.continuous.norm⟩).re := by
  simp only [haarZMod2Cont, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
    Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re]
  calc
    ‖(f 1 + f (Multiplicative.ofAdd (1 : ZMod 2))) / 2‖
        = ‖f 1 + f (Multiplicative.ofAdd (1 : ZMod 2))‖ / 2 := by rw [norm_div]; norm_num
    _ ≤ (‖f 1‖ + ‖f (Multiplicative.ofAdd (1 : ZMod 2))‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)

private lemma haarZMod2Cont_mono (f g : C(Multiplicative (ZMod 2), ℂ))
    (h : ∀ k, (f k).re ≤ (g k).re) :
    (haarZMod2Cont f).re ≤ (haarZMod2Cont g).re := by
  simp only [haarZMod2Cont, LinearMap.coe_mk, AddHom.coe_mk, Complex.div_ofNat_re, Complex.add_re]
  linarith [h 1, h (Multiplicative.ofAdd (1 : ZMod 2))]

private def altFrobZMod2 (n : ℕ) : Multiplicative (ZMod 2) :=
  if n % 2 = 0 then 1 else Multiplicative.ofAdd (1 : ZMod 2)

private lemma sum_range_two_mul (m : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range (2 * m), f n) = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private noncomputable def zmod2CharBasis : Fin 2 → C(Multiplicative (ZMod 2), ℂ) :=
  ![1, ⟨fun g => ((signCharZMod2 g : ℤ) : ℂ), continuous_of_discreteTopology⟩]

private lemma zmod2CharBasis_class (j : Fin 2) : IsClassFunction (zmod2CharBasis j) := by
  intro g k
  rw [zmod2_conj]

private lemma zmod2CharBasis_dense (f : C(Multiplicative (ZMod 2), ℂ)) (_ : IsClassFunction f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset (Fin 2)) (c : Fin 2 → ℂ),
      ∀ k : Multiplicative (ZMod 2), ‖f k - ∑ j ∈ s, c j * zmod2CharBasis j k‖ ≤ ε := by
  refine ⟨Finset.univ, ![(f 1 + f (Multiplicative.ofAdd (1 : ZMod 2))) / 2,
    (f 1 - f (Multiplicative.ofAdd (1 : ZMod 2))) / 2], fun k => ?_⟩
  have hDiff : f k - ∑ j ∈ (Finset.univ : Finset (Fin 2)),
      (![(f 1 + f (Multiplicative.ofAdd (1 : ZMod 2))) / 2,
        (f 1 - f (Multiplicative.ofAdd (1 : ZMod 2))) / 2] j) * zmod2CharBasis j k = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zmod2CharBasis,
      ContinuousMap.one_apply, ContinuousMap.coe_mk]
    have hx : Multiplicative.toAdd k = 0 ∨ Multiplicative.toAdd k = 1 := by
      generalize Multiplicative.toAdd k = x_; fin_cases x_ <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hx with h0 | h1
    · have hk : k = 1 := Multiplicative.toAdd.injective (by simpa using h0)
      subst hk
      simp [signCharZMod2]; ring
    · have hk : k = Multiplicative.ofAdd (1 : ZMod 2) :=
        Multiplicative.toAdd.injective (by simpa using h1)
      subst hk
      simp [signCharZMod2]; ring
  rw [hDiff, norm_zero]
  exact le_of_lt hε

private noncomputable def witnessJSTNonempty : JointSatoTateContext where
  scope :=
    { baseFieldId := 0
      baseSignature := .totallyReal
      hBase := Or.inl rfl
      extFieldId := 1
      extSignature := .mixedSignature
      factors := [] }
  K := Multiplicative (ZMod 2)
  Q := Multiplicative (ZMod 2)
  projQ := MonoidHom.id _
  hProjCont := continuous_id
  hProjSurj := Function.surjective_id
  C := {1}
  hConjInv := fun g x hx => by
    simp only [Finset.mem_singleton] at hx ⊢
    subst hx; simp
  numChars := 2
  coeff := ![((1 : ℂ) / 2), ((1 : ℂ) / 2)]
  χ := ![fun _ => 1, fun g => ((signCharZMod2 g : ℤ) : ℂ)]
  hIndicatorExpand := fun g => by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_singleton]
    have hx : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by
      generalize Multiplicative.toAdd g = x_; fin_cases x_ <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hx with h0 | h1
    · have hg1 : g = 1 := Multiplicative.toAdd.injective (by simpa using h0)
      subst hg1
      simp [signCharZMod2]; norm_num
    · have hgNe : g ≠ 1 := by intro h; subst h; simp at h1
      simp [hgNe, signCharZMod2]
  haarK := haarZMod2Cont
  hHaarOne := by simp [haarZMod2Cont]
  hHaarLeftInv := haarZMod2Cont_leftInv
  hHaarAbs := haarZMod2Cont_abs
  hHaarMono := haarZMod2Cont_mono
  Sample := ℕ
  samples := fun x => Finset.range (2 * (⌊x⌋₊ + 1))
  frobK := altFrobZMod2
  CharIdx := Fin 2
  charK := zmod2CharBasis
  hCharClass := zmod2CharBasis_class
  hCharDense := zmod2CharBasis_dense
  charField := fun _ _ => zeroFieldPrime
  hAllCharSum := fun j i x => by
    have hZero : zeroFieldPrime.placePrimeSum ∅ x = 0 := by
      simp [FieldPrimeContext.placePrimeSum, zeroFieldPrime]
    rw [hZero, add_zero, Finset.card_range, sum_range_two_mul]
    have hEv : ∀ k : ℕ, altFrobZMod2 (2 * k) = 1 := fun k => by simp [altFrobZMod2]
    have hOd : ∀ k : ℕ, altFrobZMod2 (2 * k + 1) = Multiplicative.ofAdd (1 : ZMod 2) := fun k => by
      simp [altFrobZMod2]
    simp only [MonoidHom.id_apply]
    fin_cases j <;> fin_cases i <;> dsimp only
    · have hEach : ∀ k : ℕ,
          (![fun _ => (1 : ℂ), fun g => ((signCharZMod2 g : ℤ) : ℂ)] ⟨0, by decide⟩
            (altFrobZMod2 (2 * k)) * zmod2CharBasis ⟨0, by decide⟩ (altFrobZMod2 (2 * k)) +
          ![fun _ => (1 : ℂ), fun g => ((signCharZMod2 g : ℤ) : ℂ)] ⟨0, by decide⟩
            (altFrobZMod2 (2 * k + 1)) * zmod2CharBasis ⟨0, by decide⟩ (altFrobZMod2 (2 * k + 1))) = 2 :=
        fun k => by simp [zmod2CharBasis]; norm_num
      rw [Finset.sum_congr rfl fun k _ => hEach k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp [haarZMod2Cont, zmod2CharBasis]
      ring
    · have hEach : ∀ k : ℕ,
          (![fun _ => (1 : ℂ), fun g => ((signCharZMod2 g : ℤ) : ℂ)] ⟨1, by decide⟩
            (altFrobZMod2 (2 * k)) * zmod2CharBasis ⟨0, by decide⟩ (altFrobZMod2 (2 * k)) +
          ![fun _ => (1 : ℂ), fun g => ((signCharZMod2 g : ℤ) : ℂ)] ⟨1, by decide⟩
            (altFrobZMod2 (2 * k + 1)) * zmod2CharBasis ⟨0, by decide⟩ (altFrobZMod2 (2 * k + 1))) = 0 :=
        fun k => by rw [hEv k, hOd k]; simp [zmod2CharBasis, signCharZMod2]
      rw [Finset.sum_congr rfl fun k _ => hEach k, Finset.sum_const_zero]
      simp [haarZMod2Cont, zmod2CharBasis, signCharZMod2]
    · have hEach : ∀ k : ℕ,
          (![fun _ => (1 : ℂ), fun g => ((signCharZMod2 g : ℤ) : ℂ)] ⟨0, by decide⟩
            (altFrobZMod2 (2 * k)) * zmod2CharBasis ⟨1, by decide⟩ (altFrobZMod2 (2 * k)) +
          ![fun _ => (1 : ℂ), fun g => ((signCharZMod2 g : ℤ) : ℂ)] ⟨0, by decide⟩
            (altFrobZMod2 (2 * k + 1)) * zmod2CharBasis ⟨1, by decide⟩ (altFrobZMod2 (2 * k + 1))) = 0 :=
        fun k => by rw [hEv k, hOd k]; simp [zmod2CharBasis, signCharZMod2]
      rw [Finset.sum_congr rfl fun k _ => hEach k, Finset.sum_const_zero]
      simp [haarZMod2Cont, zmod2CharBasis, signCharZMod2]
    · have hEach : ∀ k : ℕ,
          (![fun _ => (1 : ℂ), fun g => ((signCharZMod2 g : ℤ) : ℂ)] ⟨1, by decide⟩
            (altFrobZMod2 (2 * k)) * zmod2CharBasis ⟨1, by decide⟩ (altFrobZMod2 (2 * k)) +
          ![fun _ => (1 : ℂ), fun g => ((signCharZMod2 g : ℤ) : ℂ)] ⟨1, by decide⟩
            (altFrobZMod2 (2 * k + 1)) * zmod2CharBasis ⟨1, by decide⟩ (altFrobZMod2 (2 * k + 1))) = 2 :=
        fun k => by rw [hEv k, hOd k]; simp [zmod2CharBasis, signCharZMod2]; norm_num
      rw [Finset.sum_congr rfl fun k _ => hEach k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp [haarZMod2Cont, zmod2CharBasis, signCharZMod2]
      ring
  trivField := fun _ => zeroFieldPrime
  hTrivFieldSum := fun i x => by
    have hZero : zeroFieldPrime.placePrimeSum ∅ x = 0 := by
      simp [FieldPrimeContext.placePrimeSum, zeroFieldPrime]
    rw [hZero, add_zero, Finset.card_range, sum_range_two_mul]
    have hEv : ∀ k : ℕ, altFrobZMod2 (2 * k) = 1 := fun k => by simp [altFrobZMod2]
    have hOd : ∀ k : ℕ, altFrobZMod2 (2 * k + 1) = Multiplicative.ofAdd (1 : ZMod 2) := fun k => by
      simp [altFrobZMod2]
    simp only [MonoidHom.id_apply]
    fin_cases i <;> dsimp only
    · have hEach : ∀ k : ℕ,
          (![fun _ => (1 : ℂ), fun g => ((signCharZMod2 g : ℤ) : ℂ)] ⟨0, by decide⟩
            (altFrobZMod2 (2 * k)) +
          ![fun _ => (1 : ℂ), fun g => ((signCharZMod2 g : ℤ) : ℂ)] ⟨0, by decide⟩
            (altFrobZMod2 (2 * k + 1))) = 2 := fun _ => by simp; norm_num
      rw [Finset.sum_congr rfl fun k _ => hEach k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp [haarZMod2Cont]
      ring
    · have hEach : ∀ k : ℕ,
          (![fun _ => (1 : ℂ), fun g => ((signCharZMod2 g : ℤ) : ℂ)] ⟨1, by decide⟩
            (altFrobZMod2 (2 * k)) +
          ![fun _ => (1 : ℂ), fun g => ((signCharZMod2 g : ℤ) : ℂ)] ⟨1, by decide⟩
            (altFrobZMod2 (2 * k + 1))) = 0 :=
        fun k => by rw [hEv k, hOd k]; simp [signCharZMod2]
      rw [Finset.sum_congr rfl fun k _ => hEach k, Finset.sum_const_zero]
      simp [haarZMod2Cont, signCharZMod2]
  hPiDGrowth := by simpa [Finset.card_range] using tendsto_sqrt_log_div_two_floor
  hPiDPos := Filter.Eventually.of_forall fun x => by
    rw [Finset.card_range]
    positivity

private noncomputable def witnessJSTEmpty : JointSatoTateContext where
  scope :=
    { baseFieldId := 0
      baseSignature := .totallyReal
      hBase := Or.inl rfl
      extFieldId := 1
      extSignature := .mixedSignature
      factors := [] }
  K := Multiplicative (ZMod 2)
  Q := Multiplicative (ZMod 2)
  projQ := MonoidHom.id _
  hProjCont := continuous_id
  hProjSurj := Function.surjective_id
  C := ∅
  hConjInv := fun _ _ hx => absurd hx (Finset.notMem_empty _)
  numChars := 0
  coeff := Fin.elim0
  χ := Fin.elim0
  hIndicatorExpand := fun _ => by simp
  haarK := haarZMod2Cont
  hHaarOne := by simp [haarZMod2Cont]
  hHaarLeftInv := haarZMod2Cont_leftInv
  hHaarAbs := haarZMod2Cont_abs
  hHaarMono := haarZMod2Cont_mono
  Sample := ℕ
  samples := fun x => Finset.range (2 * (⌊x⌋₊ + 1))
  frobK := altFrobZMod2
  CharIdx := Fin 2
  charK := zmod2CharBasis
  hCharClass := zmod2CharBasis_class
  hCharDense := zmod2CharBasis_dense
  charField := fun _ i => Fin.elim0 i
  hAllCharSum := fun _ i => Fin.elim0 i
  trivField := Fin.elim0
  hTrivFieldSum := fun i => Fin.elim0 i
  hPiDGrowth := by simpa [Finset.card_range] using tendsto_sqrt_log_div_two_floor
  hPiDPos := Filter.Eventually.of_forall fun x => by
    rw [Finset.card_range]
    positivity

private lemma witnessJST_props :
    (∃ f : C(witnessJSTNonempty.K, ℂ), witnessJSTNonempty.haarIntegral f ≠ 0) ∧
    0 < witnessJSTNonempty.muC ∧ witnessJSTNonempty.muC < 1 ∧
    witnessJSTEmpty.C = ∅ ∧ witnessJSTEmpty.muC = 0 ∧
    (∀ f : C(witnessJSTEmpty.K, ℂ), witnessJSTEmpty.haarIntegral f = 0) := by
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩
  · refine ⟨1, ?_⟩
    have hVal : witnessJSTNonempty.haarIntegral 1 = (1 : ℂ) / 2 := by
      unfold JointSatoTateContext.haarIntegral JointSatoTateContext.indicatorCont
      change (((if (1 : Multiplicative (ZMod 2)) ∈ ({1} : Finset (Multiplicative (ZMod 2))) then (1 : ℂ) else 0) * 1 +
        (if Multiplicative.ofAdd (1 : ZMod 2) ∈ ({1} : Finset (Multiplicative (ZMod 2))) then (1 : ℂ) else 0) * 1) / 2) = 1 / 2
      simp [zmod2_one_ne.symm]
    rw [hVal]; norm_num
  · have hMu : witnessJSTNonempty.muC = (1 : ℝ) / 2 := by
      unfold JointSatoTateContext.muC
      change (({1} : Finset (Multiplicative (ZMod 2))).card : ℝ) /
        (Fintype.card (Multiplicative (ZMod 2)) : ℝ) = (1 : ℝ) / 2
      simp [Fintype.card_multiplicative]
    linarith
  · have hMu : witnessJSTNonempty.muC = (1 : ℝ) / 2 := by
      unfold JointSatoTateContext.muC
      change (({1} : Finset (Multiplicative (ZMod 2))).card : ℝ) /
        (Fintype.card (Multiplicative (ZMod 2)) : ℝ) = (1 : ℝ) / 2
      simp [Fintype.card_multiplicative]
    linarith
  · unfold JointSatoTateContext.muC
    change ((∅ : Finset (Multiplicative (ZMod 2))).card : ℝ) /
      (Fintype.card (Multiplicative (ZMod 2)) : ℝ) = 0
    simp
  · intro f
    unfold JointSatoTateContext.haarIntegral JointSatoTateContext.indicatorCont
    change ((0 * f 1 + 0 * f (Multiplicative.ofAdd (1 : ZMod 2))) / 2 : ℂ) = 0
    ring

/-! ### Witness 6: Synthetic graded IsogenyGaloisDescentContext (j = 1, toy rank 3 -> 2 model on Fin 3 -> ℚ, not an algebraic variety) -/

private def rankDropAct (g : Multiplicative (ZMod 2)) : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v := ![v 0, v 1, ((signCharZMod2 g : ℤ) : ℚ) * v 2]
  map_add' u v := by funext i; fin_cases i <;> simp [mul_add]
  map_smul' r v := by funext i; fin_cases i <;> simp [mul_left_comm]

private abbrev toyHY : ℕ → Type
  | 0 => ℚ
  | _ + 1 => Fin 3 → ℚ

section ToyHY

@[instance_reducible]
private def instAddToyHY : ∀ d, AddCommGroup (toyHY d)
  | 0 => inferInstanceAs (AddCommGroup ℚ)
  | _ + 1 => inferInstanceAs (AddCommGroup (Fin 3 → ℚ))

attribute [local instance] instAddToyHY

@[instance_reducible]
private def instModToyHY : ∀ d, Module ℚ (toyHY d)
  | 0 => inferInstanceAs (Module ℚ ℚ)
  | _ + 1 => inferInstanceAs (Module ℚ (Fin 3 → ℚ))

attribute [local instance] instModToyHY

private theorem instFinToyHY : ∀ d, FiniteDimensional ℚ (toyHY d)
  | 0 => inferInstanceAs (FiniteDimensional ℚ ℚ)
  | _ + 1 => inferInstanceAs (FiniteDimensional ℚ (Fin 3 → ℚ))

attribute [local instance] instFinToyHY

private def toyCupProd : ∀ {d₁ d₂ : ℕ}, toyHY d₁ →ₗ[ℚ] toyHY d₂ →ₗ[ℚ] toyHY (d₁ + d₂)
  | 0, 0 => LinearMap.mul ℚ ℚ
  | 0, _ + 1 => LinearMap.lsmul ℚ (Fin 3 → ℚ)
  | _ + 1, 0 => (LinearMap.lsmul ℚ (Fin 3 → ℚ)).flip
  | _ + 1, _ + 1 => 0

private def ncPair0 : NoncrossingPairing 0 where
  partner := Fin.elim0
  hInvol := fun i => Fin.elim0 i
  hNoFix := fun i => Fin.elim0 i
  hNoncross := fun i => Fin.elim0 i

private def ncPair1 : NoncrossingPairing 1 where
  partner := ![1, 0]
  hInvol := fun i => by fin_cases i <;> decide
  hNoFix := fun i => by fin_cases i <;> decide
  hNoncross := fun i j hij hjp => by
    fin_cases i <;> dsimp only <;> fin_cases j <;> simp at hij hjp ⊢

private lemma ncPair1_unique (P : NoncrossingPairing 1) : P = ncPair1 := by
  ext i
  fin_cases i <;> dsimp only
  · have h0 : P.partner 0 ≠ 0 := P.hNoFix 0
    have hVal : P.partner 0 = 0 ∨ P.partner 0 = 1 := by
      generalize P.partner 0 = x_; fin_cases x_ <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hVal with h | h
    · exact absurd h h0
    · exact congrArg Fin.val h
  · have h1 : P.partner 1 ≠ 1 := P.hNoFix 1
    have hVal : P.partner 1 = 0 ∨ P.partner 1 = 1 := by
      generalize P.partner 1 = x_; fin_cases x_ <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hVal with h | h
    · exact congrArg Fin.val h
    · exact absurd h h1

private lemma ncPair1_altTensor_eval (w : Fin 2 → Fin 2) :
    ncPair1.altTensor w = alt2Form (w 0) (w 1) := by
  unfold NoncrossingPairing.altTensor
  rw [Fin.prod_univ_two]
  simp [ncPair1]

private lemma ncPair1_altTensor_mem_inv : ncPair1.altTensor ∈ sl2TensorInvSubspace 1 := by
  intro A hA
  funext w
  unfold sl2TensorAct
  have hSum : ∀ f : (Fin 2 → Fin 2) → ℚ,
      (∑ u : Fin 2 → Fin 2, f u) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
    intro f
    have hUniv : (Finset.univ : Finset (Fin 2 → Fin 2)) =
        {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have h0 : u 0 = 0 ∨ u 0 = 1 := by generalize u 0 = x_; fin_cases x_ <;> decide
      have h1 : u 1 = 0 ∨ u 1 = 1 := by generalize u 1 = x_; fin_cases x_ <;> decide
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · left; funext i; fin_cases i <;> assumption
      · right; left; funext i; fin_cases i <;> assumption
      · right; right; left; funext i; fin_cases i <;> assumption
      · right; right; right; funext i; fin_cases i <;> assumption
    rw [hUniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hSum]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ncPair1_altTensor_eval, alt2Form]
  have hDet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hA
  have h0 : w 0 = 0 ∨ w 0 = 1 := by
    generalize w 0 = x_; fin_cases x_ <;> [exact Or.inl rfl; exact Or.inr rfl]
  have h1 : w 1 = 0 ∨ w 1 = 1 := by
    generalize w 1 = x_; fin_cases x_ <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · simp [Fin.prod_univ_two, h0, h1]; ring
  · simp [Fin.prod_univ_two, h0, h1]; linear_combination hDet
  · simp [Fin.prod_univ_two, h0, h1]; linear_combination -hDet
  · simp [Fin.prod_univ_two, h0, h1]; ring

private def toyNonCMIdx : ℕ → Type
  | 0 => Unit
  | 1 => Fin 3
  | _ + 2 => PEmpty

private def toyNonCMInvMap : ∀ q : ℕ, toyNonCMIdx q → ((Fin (2 * q) → Fin 2) → ℚ) →ₗ[ℚ] toyHY (2 * q)
  | 0, _ => LinearMap.proj Fin.elim0
  | 1, ι => (LinearMap.smulRight (LinearMap.proj (![0, 1] : Fin 2 → Fin 2)) (Pi.single ι (1 : ℚ)))
  | _ + 2, ι => PEmpty.elim ι

private def witnessRankDrop : IsogenyGaloisDescentContext where
  j := 1
  G := Multiplicative (ZMod 2)
  H_Y := toyHY
  instAddHY := instAddToyHY
  instModHY := instModToyHY
  instFinHY := instFinToyHY
  V_X := Fin 3 → ℚ
  pull := LinearMap.id
  push := LinearMap.id
  deg := 1
  hDegPos := le_refl 1
  hPullPush := fun v => by simp
  act := rankDropAct
  hActOne := fun v => by funext i; fin_cases i <;> simp [rankDropAct]
  hActMul := fun g h v => by
    funext i; fin_cases i <;> simp [rankDropAct, map_mul, Units.val_mul, mul_assoc]
  AlgY := fun _ => ⊤
  unitH0 := (1 : ℚ)
  hUnitAlg := trivial
  cupProd := toyCupProd
  hAlgCup := fun _ _ _ _ => trivial
  deg2Lefschetz := ⊤
  hDeg2Alg := le_top
  cmHodgeAlg := fun d => match d with | 0 => ⊤ | _ + 1 => ⊥
  hCMAlg := fun _ => le_top
  nonCMIdx := toyNonCMIdx
  nonCMInvMap := toyNonCMInvMap
  hAltToLefschetz := fun q ι P => by
    cases q with
    | zero =>
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      change P.altTensor Fin.elim0 = (1 : ℚ)
      simp [NoncrossingPairing.altTensor]
    | succ q' =>
      cases q' with
      | zero =>
        let ι' : Fin 3 := ι
        refine ⟨![Pi.single ι' (1 : ℚ)], fun _ => trivial, ?_⟩
        have hP : P = ncPair1 := ncPair1_unique P
        subst hP
        change (ncPair1.altTensor ![0, 1]) • Pi.single ι' (1 : ℚ) =
          (1 : ℚ) • Pi.single ι' (1 : ℚ)
        rw [ncPair1_altTensor_eval]
        simp [alt2Form]
      | succ _ =>
        exact PEmpty.elim ι
  kunnethTerm := fun a => if a.1 = 2 then ⊤ else ⊥
  hKunnethSpan := by
    apply top_unique
    exact le_iSup_of_le ⟨2, by decide⟩ (by simp)
  hCentralSL2Fix := fun a v hv => by
    by_cases h2 : a.1 = 2
    · rw [h2]; norm_num
    · simp only [h2, ↓reduceIte, Submodule.mem_bot] at hv
      rw [hv, smul_zero]
  hEvenKunnethCup := fun p hp => by
    cases p with
    | zero =>
      simp
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      intro v _
      have hBasis : ∀ ι : Fin 3, Pi.single ι (1 : ℚ) ∈ Submodule.span ℚ
          {v : toyHY 2 | ∃ (r : ℕ) (qs : Fin r → ℕ)
            (hDeg : gradedCupDeg 0 r qs = 2)
            (ιs : ∀ i : Fin r, toyNonCMIdx (qs i))
            (xs : ∀ i : Fin r, toyHY (2 * qs i))
            (z : toyHY 0),
            (∀ i : Fin r, 2 * qs i < 3) ∧
            (∀ i : Fin r, xs i ∈ (sl2TensorInvSubspace (qs i)).map (toyNonCMInvMap (qs i) (ιs i))) ∧
            z ∈ (⊤ : Submodule ℚ ℚ) ∧
            v = hDeg ▸ gradedCupMulti toyCupProd 0 r qs xs z} := by
        intro ι
        apply Submodule.subset_span
        refine ⟨1, fun _ => 1, rfl, fun _ => ι, fun _ => Pi.single ι (1 : ℚ), (1 : ℚ),
          fun _ => by norm_num, fun _ => ?_, trivial, ?_⟩
        · refine ⟨ncPair1.altTensor, ncPair1_altTensor_mem_inv, ?_⟩
          change (ncPair1.altTensor ![0, 1]) • Pi.single ι (1 : ℚ) = Pi.single ι (1 : ℚ)
          rw [ncPair1_altTensor_eval]; simp [alt2Form]
        · change Pi.single ι (1 : ℚ) = (1 : ℚ) • Pi.single ι (1 : ℚ)
          simp
      have hDecomp : v = v 0 • Pi.single 0 (1 : ℚ) + v 1 • Pi.single 1 (1 : ℚ) +
          v 2 • Pi.single 2 (1 : ℚ) := by
        funext i; fin_cases i <;> simp
      rw [hDecomp]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (hBasis 0))
          (Submodule.smul_mem _ _ (hBasis 1)))
        (Submodule.smul_mem _ _ (hBasis 2))
  hAlgStable := fun _ _ _ => by simp

end ToyHY

private lemma witnessRankDrop_ranks :
    witnessRankDrop.j = 1 ∧
    Module.finrank ℚ (witnessRankDrop.H_Y 0) = 1 ∧
    witnessRankDrop.kunnethTerm ⟨0, Nat.zero_lt_succ _⟩ = ⊥ ∧
    Module.finrank ℚ (witnessRankDrop.AlgY_top.map witnessRankDrop.pull) = 3 ∧
    Module.finrank ℚ witnessRankDrop.rationalCycleSubspace = 2 := by
  have hMapTop : witnessRankDrop.AlgY_top.map witnessRankDrop.pull = ⊤ := by
    change Submodule.map LinearMap.id (⊤ : Submodule ℚ (Fin 3 → ℚ)) = ⊤
    exact Submodule.map_id ⊤
  have hRank3 : Module.finrank ℚ (witnessRankDrop.AlgY_top.map witnessRankDrop.pull) = 3 := by
    rw [hMapTop, finrank_top]
    exact Module.finrank_fin_fun ℚ
  have hMemIff : ∀ v : Fin 3 → ℚ, v ∈ witnessRankDrop.rationalCycleSubspace ↔ v 2 = 0 := by
    intro v
    change (v ∈ Submodule.map (LinearMap.id (R := ℚ) (M := Fin 3 → ℚ)) ⊤ ∧
      ∀ g : Multiplicative (ZMod 2), rankDropAct g v = v) ↔ v 2 = 0
    constructor
    · intro ⟨_, hInv⟩
      have h1 := congrFun (hInv (Multiplicative.ofAdd (1 : ZMod 2))) 2
      have hSgn : ((signCharZMod2 (Multiplicative.ofAdd (1 : ZMod 2)) : ℤ) : ℚ) = -1 := by
        simp [signCharZMod2]
      simp only [rankDropAct, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, hSgn] at h1
      linarith
    · intro hv2
      refine ⟨⟨v, trivial, rfl⟩, fun g => ?_⟩
      funext i
      fin_cases i <;> dsimp only
      · rfl
      · rfl
      · change ((signCharZMod2 g : ℤ) : ℚ) * v 2 = v 2
        rw [hv2, mul_zero]
  let e : (Fin 2 → ℚ) ≃ₗ[ℚ] witnessRankDrop.rationalCycleSubspace :=
    { toFun := fun w => ⟨![w 0, w 1, 0], (hMemIff _).mpr rfl⟩
      invFun := fun u => ![u.1 0, u.1 1]
      map_add' := fun u v => by
        apply Subtype.ext; funext i; fin_cases i <;> dsimp only
        · rfl
        · rfl
        · exact (add_zero (0 : ℚ)).symm
      map_smul' := fun r u => by
        apply Subtype.ext; funext i; fin_cases i <;> dsimp only
        · rfl
        · rfl
        · exact (mul_zero r).symm
      left_inv := fun w => by funext i; fin_cases i <;> rfl
      right_inv := fun u => by
        apply Subtype.ext; funext i; fin_cases i <;> dsimp only
        · rfl
        · rfl
        · exact ((hMemIff u.1).mp u.2).symm }
  have hRank2 : Module.finrank ℚ witnessRankDrop.rationalCycleSubspace = 2 := by
    rw [← e.finrank_eq]
    exact Module.finrank_fin_fun ℚ
  have hH0 : Module.finrank ℚ (witnessRankDrop.H_Y 0) = 1 := by
    change Module.finrank ℚ ℚ = 1
    exact Module.finrank_self ℚ
  have hKun0 : witnessRankDrop.kunnethTerm ⟨0, Nat.zero_lt_succ _⟩ = ⊥ := by
    change (⊥ : Submodule ℚ (Fin 3 → ℚ)) = ⊥
    rfl
  exact ⟨rfl, hH0, hKun0, hRank3, hRank2⟩

/-! ### Witness 7: Synthetic PairRepresentationData with nontrivial δ on ker resP (motivated by Remark 4.2; ZMod 2 over Unit, no actual mixed-signature field) -/

private def toyRMFactor : RealMultiplicationFactor where
  dim := 2
  hDimPos := by norm_num
  centralizerDimOverE := 1
  geomEndEqRealField := True
  hGeomEndDim := fun _ => rfl

private def witnessMixedDeltaScope : CompletedPairScope where
  baseFieldId := 0
  baseSignature := .totallyReal
  hBase := Or.inl rfl
  twistFieldId := 0
  twistSignature := .totallyReal
  hTwist := Or.inl rfl
  m := 1
  n := 1
  factor₁ := some toyRMFactor
  factor₂ := some toyRMFactor
  hFactor₁ := fun _ => ⟨toyRMFactor, rfl, trivial⟩
  hFactor₂ := fun _ => ⟨toyRMFactor, rfl, trivial⟩

private def witnessMixedDeltaRep : PairRepresentationData where
  scope := witnessMixedDeltaScope
  isQuadTwist := True
  GalP := Unit
  GalP' := Multiplicative (ZMod 2)
  resP := 1
  hResSurj := fun _ => ⟨1, rfl⟩
  δ := signCharZMod2
  V_tau := ℂ
  τ_P := fun _ => LinearMap.id
  hTauOne := fun _ => rfl
  hTauMul := fun _ _ _ => rfl

private lemma witnessMixedDeltaRep_props :
    witnessMixedDeltaRep.scope.m = 1 ∧
    witnessMixedDeltaRep.scope.n = 1 ∧
    witnessMixedDeltaRep.isQuadTwist ∧
    (∃ g' : witnessMixedDeltaRep.GalP',
      witnessMixedDeltaRep.resP g' = 1 ∧ witnessMixedDeltaRep.δ g' ≠ 1) ∧
    witnessMixedDeltaRep.tauFixedDim = 1 ∧
    witnessMixedDeltaRep.invariantDim = 0 := by
  have hKer : ∃ g' : witnessMixedDeltaRep.GalP',
      witnessMixedDeltaRep.resP g' = 1 ∧ witnessMixedDeltaRep.δ g' ≠ 1 := by
    refine ⟨Multiplicative.ofAdd (1 : ZMod 2), rfl, ?_⟩
    intro h
    have hVal : ((signCharZMod2 (Multiplicative.ofAdd (1 : ZMod 2)) : ℤˣ) : ℤ) = 1 := by
      change ((witnessMixedDeltaRep.δ (Multiplicative.ofAdd (1 : ZMod 2)) : ℤˣ) : ℤ) = 1
      rw [h]; rfl
    simp [signCharZMod2] at hVal
  have hFixedTop : witnessMixedDeltaRep.tauFixedSubspace = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v _
    rfl
  have hFixedDim : witnessMixedDeltaRep.tauFixedDim = 1 := by
    unfold PairRepresentationData.tauFixedDim
    rw [hFixedTop, finrank_top]
    exact Module.finrank_self ℂ
  have hTwistBot : witnessMixedDeltaRep.twistHomSubspace = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have h1 := hv (Multiplicative.ofAdd (1 : ZMod 2))
    have hSgn : ((signCharZMod2 (Multiplicative.ofAdd (1 : ZMod 2)) : ℤ) ^ 1 : ℤ) = -1 := by
      simp [signCharZMod2]
    let w : ℂ := v
    have hw : w = (((signCharZMod2 (Multiplicative.ofAdd (1 : ZMod 2)) : ℤ) ^ 1 : ℤ) : ℂ) • w := h1
    rw [hSgn] at hw
    have h2 : (2 : ℂ) * w = 0 := by
      have hNeg : w = -w := by simpa using hw
      linear_combination hNeg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hInvDim : witnessMixedDeltaRep.invariantDim = 0 := by
    unfold PairRepresentationData.invariantDim PairRepresentationData.twistHomDim
    rw [hTwistBot, finrank_bot, mul_zero]
  exact ⟨rfl, rfl, trivial, hKer, hFixedDim, hInvDim⟩

/-! ### Witness 8: Negative odd weight w = -1 PureTensorComparisonContext -/

private abbrev trivSignTorus : SignGroupedTorusContext where
  GD := Unit
  c := 0
  ε := Fin.elim0
  X := PUnit.{1}
  q := 0
  hSurj := fun _ => ⟨Fin.elim0, rfl⟩
  act := fun _ _ => PUnit.unit
  hActCompat := fun _ _ => rfl

private lemma isCompletelyReducible_triv_C :
    IsCompletelyReducible (fun _ : Unit => (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) := by
  intro W _
  rcases Submodule.exists_isCompl W with ⟨W', hC⟩
  exact ⟨W', fun _ => by simp, hC⟩

private lemma isCompletelyReducible_triv_Fin0 :
    IsCompletelyReducible (fun _ : Unit => (LinearMap.id : (Fin 0 → ℂ) →ₗ[ℂ] (Fin 0 → ℂ))) := by
  intro W _
  rcases Submodule.exists_isCompl W with ⟨W', hC⟩
  exact ⟨W', fun _ => by simp, hC⟩

private noncomputable def witnessNegOddPureTensor : PureTensorComparisonContext where
  scope :=
    { baseFieldId := 0
      baseSignature := .cm
      hBase := Or.inr rfl
      extFieldId := 1
      extSignature := .mixedSignature
      factors := [] }
  parity := { w := -1, V := ℂ, evenInvDim := 3 }
  G_alg := Unit
  M_space := Fin 0 → ℂ
  Ind_space := Fin 0 → ℂ
  actM := fun _ => LinearMap.id
  hActMOne := fun _ => rfl
  hActMMul := fun _ _ _ => rfl
  actInd := fun _ => LinearMap.id
  hActIndOne := fun _ => rfl
  hActIndMul := fun _ _ _ => rfl
  emb := LinearMap.id
  hEmbInj := Function.injective_id
  hEmbEquiv := fun _ _ => rfl
  hIndReductive := isCompletelyReducible_triv_Fin0
  hFixedDimMatch := by
    have hOdd : Odd (-1 : ℤ) := ⟨-1, by norm_num⟩
    have hNotEven : ¬ Even (-1 : ℤ) := Int.not_even_iff_odd.mpr hOdd
    have hBot : linearFixedSubspace (fun _ : Unit => (LinearMap.id : (Fin 0 → ℂ) →ₗ[ℂ] (Fin 0 → ℂ))) = ⊥ := by
      ext v
      simp only [Submodule.mem_bot]
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · intro hv; rw [hv]; exact Submodule.zero_mem _
    rw [hBot, finrank_bot]
    simp [expectedInvDim, hNotEven]
  complementField := zeroFieldPrime
  clifford :=
    { signTorus := trivSignTorus
      frobLabel := fun _ => (1 : Unit)
      numOrbits := 0
      stab := fun o => o.elim0
      instDecMemStab := fun o => o.elim0
      lam := fun o => o.elim0
      hStabSub := fun o => o.elim0
      nLift := fun o => o.elim0
      hNLiftMap := fun o => o.elim0
      hNLiftSurv := fun o => o.elim0
      nonCMDim := fun o => o.elim0
      stepK := fun o => o.elim0
      stepH := fun o => o.elim0
      hStepKUnitary := fun o => o.elim0
      conjMat := fun o => o.elim0
      conjMatInv := fun o => o.elim0
      hConjInv := fun o => o.elim0
      hConjInv' := fun o => o.elim0
      hStepConj := fun o => o.elim0
      stepEK := fun o => o.elim0
      stepEH := fun o => o.elim0
      hStepEKUnit := fun o => o.elim0
      hStepEHUnit := fun o => o.elim0
      hFirstReturnCMAgree := fun o => o.elim0
      rhoDim := fun o => o.elim0
      rho := fun o => o.elim0
      isTrivialBType := fun o => o.elim0
      instDecTriv := fun o => o.elim0 }
  frobElemM := fun _ => ()
  hLocalTraceMatch := fun _ _ _ => by
    simp [CliffordOrbitContext.traceK]
  hInvDimMatch := by
    have hOdd : Odd (-1 : ℤ) := ⟨-1, by norm_num⟩
    have hNotEven : ¬ Even (-1 : ℤ) := Int.not_even_iff_odd.mpr hOdd
    simp [CliffordOrbitContext.invDimK, expectedInvDim, hNotEven]
  hComplementTrace := fun _ _ _ => by
    simp [zeroFieldPrime, CliffordOrbitContext.traceH, CliffordOrbitContext.invDimH]
  L_incomplete := fun _ => 1
  zeta_incomplete := fun _ => 1
  hZeta_mero := (analyticOnNhd_const (v := (1 : ℂ))).meromorphicOn
  hEulerAbsoluteConv := fun _ _ => by simp [zeroFieldPrime, zeroPrimeEstimate]

/-! ### Witnesses 9 & 10: Synthetic meromorphic models for m = n = 0 and m = n = 2 -/

private noncomputable def toyEpsF (u : ℂ) : ℂ :=
  Complex.exp (((1 : ℂ) / 2 - u) * Complex.log 5)

private noncomputable def toyLambdaF (u : ℂ) : ℂ :=
  Complex.exp (((1 : ℂ) / 2 - u) * (Complex.log 5 / 2)) *
    ((u - (1 : ℂ) / 2) ^ 2 / (u * (u - 1)))

private lemma toyEpsF_unit : HolomorphicUnitOn toyEpsF Set.univ := by
  refine ⟨?_, fun u _ => Complex.exp_ne_zero _⟩
  exact (((differentiableOn_const _).sub differentiableOn_id).mul (differentiableOn_const _)).cexp

private lemma toyEpsF_at_two_ne_one : toyEpsF 2 ≠ 1 := by
  unfold toyEpsF
  intro hEq
  have hNorm := congrArg (fun z : ℂ => ‖z‖) hEq
  simp only [Complex.norm_exp, norm_one] at hNorm
  have hRe : (((1 : ℂ) / 2 - 2) * Complex.log 5).re = -(3 : ℝ) / 2 * Real.log 5 := by
    have hLog5 : Complex.log (5 : ℂ) = ((Real.log 5 : ℝ) : ℂ) := by
      rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, Complex.ofReal_log (by norm_num)]
    rw [hLog5]
    have hC : ((1 : ℂ) / 2 - 2) * ((Real.log 5 : ℝ) : ℂ) =
        (((-(3 : ℝ) / 2 * Real.log 5 : ℝ)) : ℂ) := by push_cast; ring
    rw [hC, Complex.ofReal_re]
  rw [hRe] at hNorm
  have hExpLt : Real.exp (-(3 : ℝ) / 2 * Real.log 5) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hPos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    linarith
  linarith

private lemma toyLambdaF_funcEq (u : ℂ) : toyLambdaF u = toyEpsF u * toyLambdaF (1 - u) := by
  unfold toyLambdaF toyEpsF
  have hExp :
      Complex.exp (((1 : ℂ) / 2 - u) * Complex.log 5) *
        Complex.exp (((1 : ℂ) / 2 - (1 - u)) * (Complex.log 5 / 2)) =
      Complex.exp (((1 : ℂ) / 2 - u) * (Complex.log 5 / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hRat : ((1 - u - (1 : ℂ) / 2) ^ 2 / ((1 - u) * (1 - u - 1))) =
      ((u - (1 : ℂ) / 2) ^ 2 / (u * (u - 1))) := by
    have h1 : (1 - u - (1 : ℂ) / 2) ^ 2 = (u - (1 : ℂ) / 2) ^ 2 := by ring
    have h2 : (1 - u) * (1 - u - 1) = u * (u - 1) := by ring
    rw [h1, h2]
  rw [← mul_assoc, hExp, hRat]

private lemma toyLambdaF_mero : MeromorphicOn toyLambdaF Set.univ := by
  unfold toyLambdaF
  have hExp : MeromorphicOn (fun u : ℂ => Complex.exp (((1 : ℂ) / 2 - u) * (Complex.log 5 / 2))) Set.univ := by
    have hDiff : DifferentiableOn ℂ (fun u : ℂ => Complex.exp (((1 : ℂ) / 2 - u) * (Complex.log 5 / 2))) Set.univ :=
      (((differentiableOn_const _).sub differentiableOn_id).mul (differentiableOn_const _)).cexp
    exact fun u hu => (hDiff.analyticAt (isOpen_univ.mem_nhds hu)).meromorphicAt
  exact hExp.mul ((((MeromorphicOn.id).sub (MeromorphicOn.const _)).pow 2).div
    ((MeromorphicOn.id).mul ((MeromorphicOn.id).sub (MeromorphicOn.const _))))

private lemma toyLambdaF_analyticAt {u : ℂ} (h0 : u ≠ 0) (h1 : u ≠ 1) :
    AnalyticAt ℂ toyLambdaF u := by
  unfold toyLambdaF
  have hExp : AnalyticAt ℂ (fun z : ℂ => Complex.exp (((1 : ℂ) / 2 - z) * (Complex.log 5 / 2))) u := by
    have hDiff : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (((1 : ℂ) / 2 - z) * (Complex.log 5 / 2))) Set.univ :=
      (((differentiableOn_const _).sub differentiableOn_id).mul (differentiableOn_const _)).cexp
    exact hDiff.analyticAt (isOpen_univ.mem_nhds (mem_univ u))
  exact hExp.mul (((analyticAt_id.sub analyticAt_const).pow 2).div
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)) (mul_ne_zero h0 (sub_ne_zero.mpr h1)))

private lemma toyLambdaF_ne_zero {u : ℂ} (h0 : u ≠ 0) (h1 : u ≠ 1) (hHalf : u ≠ (1 : ℂ) / 2) :
    toyLambdaF u ≠ 0 := by
  unfold toyLambdaF
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hHalf)) (mul_ne_zero h0 (sub_ne_zero.mpr h1)))

private lemma toyLambdaF_pole1 : meromorphicOrderAt toyLambdaF 1 = (-1 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (toyLambdaF_mero 1 (mem_univ 1))]
  let g : ℂ → ℂ := fun z =>
    Complex.exp (((1 : ℂ) / 2 - z) * (Complex.log 5 / 2)) * ((z - (1 : ℂ) / 2) ^ 2 / z)
  have hg_ana : AnalyticAt ℂ g 1 := by
    have hExp : AnalyticAt ℂ (fun z : ℂ => Complex.exp (((1 : ℂ) / 2 - z) * (Complex.log 5 / 2))) 1 := by
      have hDiff : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (((1 : ℂ) / 2 - z) * (Complex.log 5 / 2))) Set.univ :=
        (((differentiableOn_const _).sub differentiableOn_id).mul (differentiableOn_const _)).cexp
      exact hDiff.analyticAt (isOpen_univ.mem_nhds (mem_univ 1))
    exact hExp.mul (((analyticAt_id.sub analyticAt_const).pow 2).div analyticAt_id one_ne_zero)
  have hg_ne : g 1 ≠ 0 := by
    dsimp [g]
    exact mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (pow_ne_zero 2 (by norm_num)) one_ne_zero)
  refine ⟨g, hg_ana, hg_ne, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hz)
  dsimp [toyLambdaF, g]
  rw [zpow_neg_one]
  field_simp [hne]

private lemma toyLambdaF_ord_zero {u : ℂ} (h0 : u ≠ 0) (h1 : u ≠ 1) (hHalf : u ≠ (1 : ℂ) / 2) :
    meromorphicOrderAt toyLambdaF u = (0 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (toyLambdaF_analyticAt h0 h1).meromorphicAt]
  exact ⟨toyLambdaF, toyLambdaF_analyticAt h0 h1, toyLambdaF_ne_zero h0 h1 hHalf,
    Filter.Eventually.of_forall fun _ => by simp⟩

private lemma toyLambdaF_ord_half : (0 : WithTop ℤ) < meromorphicOrderAt toyLambdaF ((1 : ℂ) / 2) := by
  have hOrd2 : meromorphicOrderAt toyLambdaF ((1 : ℂ) / 2) = (2 : ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (toyLambdaF_mero _ (mem_univ _))]
    let g : ℂ → ℂ := fun z =>
      Complex.exp (((1 : ℂ) / 2 - z) * (Complex.log 5 / 2)) / (z * (z - 1))
    have hDenNe : ((1 : ℂ) / 2) * ((1 : ℂ) / 2 - 1) ≠ 0 := by norm_num
    have hg_ana : AnalyticAt ℂ g ((1 : ℂ) / 2) := by
      have hExp : AnalyticAt ℂ (fun z : ℂ => Complex.exp (((1 : ℂ) / 2 - z) * (Complex.log 5 / 2))) ((1 : ℂ) / 2) := by
        have hDiff : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (((1 : ℂ) / 2 - z) * (Complex.log 5 / 2))) Set.univ :=
          (((differentiableOn_const _).sub differentiableOn_id).mul (differentiableOn_const _)).cexp
        exact hDiff.analyticAt (isOpen_univ.mem_nhds (mem_univ _))
      exact hExp.div (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)) hDenNe
    have hg_ne : g ((1 : ℂ) / 2) ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) hDenNe
    refine ⟨g, hg_ana, hg_ne, Filter.Eventually.of_forall fun z => ?_⟩
    dsimp [toyLambdaF, g]
    rw [zpow_two]
    ring
  rw [hOrd2]
  exact WithTop.coe_lt_coe.mpr (by norm_num)

private lemma toyLambdaF_two_ne_three : toyLambdaF 2 ≠ toyLambdaF 3 := by
  intro hEq
  have hNorm := congrArg (fun z : ℂ => ‖z‖) hEq
  have hLog5 : Complex.log (5 : ℂ) = ((Real.log 5 : ℝ) : ℂ) := by
    rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, Complex.ofReal_log (by norm_num)]
  have hN2 : ‖toyLambdaF 2‖ = Real.exp (-(3 : ℝ) / 4 * Real.log 5) * (9 / 8 : ℝ) := by
    unfold toyLambdaF
    rw [norm_mul, Complex.norm_exp, hLog5]
    have hRe : (((1 : ℂ) / 2 - 2) * (((Real.log 5 : ℝ) : ℂ) / 2)).re = -(3 : ℝ) / 4 * Real.log 5 := by
      have hC : ((1 : ℂ) / 2 - 2) * (((Real.log 5 : ℝ) : ℂ) / 2) =
          ((-(3 : ℝ) / 4 * Real.log 5 : ℝ) : ℂ) := by push_cast; ring
      rw [hC, Complex.ofReal_re]
    have hRat : ((2 - (1 : ℂ) / 2) ^ 2 / (2 * (2 - 1))) = ((9 / 8 : ℝ) : ℂ) := by push_cast; norm_num
    rw [hRe, hRat, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hN3 : ‖toyLambdaF 3‖ = Real.exp (-(5 : ℝ) / 4 * Real.log 5) * (25 / 24 : ℝ) := by
    unfold toyLambdaF
    rw [norm_mul, Complex.norm_exp, hLog5]
    have hRe : (((1 : ℂ) / 2 - 3) * (((Real.log 5 : ℝ) : ℂ) / 2)).re = -(5 : ℝ) / 4 * Real.log 5 := by
      have hC : ((1 : ℂ) / 2 - 3) * (((Real.log 5 : ℝ) : ℂ) / 2) =
          ((-(5 : ℝ) / 4 * Real.log 5 : ℝ) : ℂ) := by push_cast; ring
      rw [hC, Complex.ofReal_re]
    have hRat : ((3 - (1 : ℂ) / 2) ^ 2 / (3 * (3 - 1))) = ((25 / 24 : ℝ) : ℂ) := by push_cast; norm_num
    rw [hRe, hRat, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rw [hN2, hN3] at hNorm
  have hLogPos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hExpLt : Real.exp (-(5 : ℝ) / 4 * Real.log 5) < Real.exp (-(3 : ℝ) / 4 * Real.log 5) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hExpPos : 0 < Real.exp (-(5 : ℝ) / 4 * Real.log 5) := Real.exp_pos _
  nlinarith

private lemma toyLambdaF_trigIneq (t : ℝ) (ht : t ≠ 0) :
    ∀ᶠ σ : ℝ in nhdsWithin 1 (Ioi 1),
      (1 : ℝ) ≤ ‖toyLambdaF (σ : ℂ)‖ ^ 3 * ‖toyLambdaF ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
        ‖toyLambdaF ((σ : ℂ) + (2 * t : ℂ) * Complex.I)‖ := by
  have h1t_ne0 : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num at this
  have h1t_ne1 : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by intro h; have := congrArg Complex.im h; simp [ht] at this
  have h1t_neH : (1 : ℂ) + (t : ℂ) * Complex.I ≠ (1 : ℂ) / 2 := by intro h; have := congrArg Complex.re h; norm_num at this
  have h2t_ne0 : (1 : ℂ) + (2 * t : ℂ) * Complex.I ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num at this
  have h2t_ne1 : (1 : ℂ) + (2 * t : ℂ) * Complex.I ≠ 1 := by intro h; have := congrArg Complex.im h; simp [ht] at this
  have h2t_neH : (1 : ℂ) + (2 * t : ℂ) * Complex.I ≠ (1 : ℂ) / 2 := by intro h; have := congrArg Complex.re h; norm_num at this
  have hT_pos : 0 < ‖toyLambdaF (1 + (t : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (toyLambdaF_ne_zero h1t_ne0 h1t_ne1 h1t_neH)
  have h2T_pos : 0 < ‖toyLambdaF (1 + (2 * t : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (toyLambdaF_ne_zero h2t_ne0 h2t_ne1 h2t_neH)
  have hPoleTop : Tendsto (fun σ : ℝ => ‖toyLambdaF (σ : ℂ)‖) (nhdsWithin 1 (Ioi 1)) atTop := by
    rcases (meromorphicOrderAt_eq_int_iff (toyLambdaF_mero 1 (mem_univ 1))).mp toyLambdaF_pole1 with
      ⟨g, hg_ana, hg_ne, hFac⟩
    have hPath1 : Tendsto (fun σ : ℝ => (σ : ℂ)) (nhdsWithin 1 (Ioi 1)) (nhds (1 : ℂ)) := by
      have h1 : ((1 : ℝ) : ℂ) = 1 := by simp
      simpa [h1] using (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hPathNe : Tendsto (fun σ : ℝ => (σ : ℂ)) (nhdsWithin 1 (Ioi 1)) (nhdsWithin 1 {1}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]; refine ⟨hPath1, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp only [mem_compl_iff, mem_singleton_iff]
      intro hEq; have hgt : 1 < σ := mem_Ioi.mp hσ
      have hR : σ = 1 := Complex.ofReal_injective (by simpa using hEq); linarith
    have hgLim : Tendsto (fun σ : ℝ => ‖g (σ : ℂ)‖) (nhdsWithin 1 (Ioi 1)) (nhds ‖g 1‖) :=
      (hg_ana.continuousAt.norm.tendsto).comp hPath1
    have hInvTop : Tendsto (fun σ : ℝ => (σ - 1)⁻¹) (nhdsWithin 1 (Ioi 1)) atTop := by
      have hSub : Tendsto (fun σ : ℝ => σ - 1) (nhdsWithin 1 (Ioi 1)) (nhdsWithin 0 (Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
        · have hC : Continuous (fun σ : ℝ => σ - 1) := continuous_id.sub continuous_const
          have h0 : (1 : ℝ) - 1 = 0 := by norm_num
          simpa [h0] using (hC.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with σ hσ; exact sub_pos.mpr (mem_Ioi.mp hσ)
      exact tendsto_inv_nhdsGT_zero.comp hSub
    have hgPos : 0 < ‖g 1‖ := norm_pos_iff.mpr hg_ne
    have hEvG : ∀ᶠ σ : ℝ in nhdsWithin 1 (Ioi 1), ‖g 1‖ / 2 < ‖g (σ : ℂ)‖ :=
      hgLim.eventually (Ioi_mem_nhds (by linarith))
    rw [tendsto_atTop]; intro M
    have hEvInv : ∀ᶠ σ : ℝ in nhdsWithin 1 (Ioi 1), M / (‖g 1‖ / 2) < (σ - 1)⁻¹ :=
      hInvTop.eventually (eventually_gt_atTop _)
    filter_upwards [self_mem_nhdsWithin, hPathNe.eventually hFac, hEvG, hEvInv] with σ hσ hEq hG hI
    have hPos : 0 < σ - 1 := sub_pos.mpr (mem_Ioi.mp hσ)
    rw [hEq, zpow_neg_one, smul_eq_mul, norm_mul, norm_inv]
    have hNormSub : ‖(σ : ℂ) - 1‖ = σ - 1 := by
      have hC : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPos]
    rw [hNormSub]
    have hHalfPos : 0 < ‖g 1‖ / 2 := by linarith
    have h1 : M < (σ - 1)⁻¹ * (‖g 1‖ / 2) := (div_lt_iff₀ hHalfPos).mp hI
    have h2 : (σ - 1)⁻¹ * (‖g 1‖ / 2) ≤ (σ - 1)⁻¹ * ‖g (σ : ℂ)‖ :=
      mul_le_mul_of_nonneg_left hG.le (inv_nonneg.mpr hPos.le)
    linarith
  have hPathT : Tendsto (fun σ : ℝ => ‖toyLambdaF ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      (nhdsWithin 1 (Ioi 1)) (nhds ‖toyLambdaF (1 + (t : ℂ) * Complex.I)‖) := by
    have hP : Tendsto (fun σ : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I)
        (nhdsWithin 1 (Ioi 1)) (nhds (1 + (t : ℂ) * Complex.I)) := by
      have hC : Continuous (fun σ : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      have h1 : ((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I = 1 + (t : ℂ) * Complex.I := by simp
      simpa [h1] using (hC.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact (toyLambdaF_analyticAt h1t_ne0 h1t_ne1).continuousAt.norm.tendsto.comp hP
  have hPath2T : Tendsto (fun σ : ℝ => ‖toyLambdaF ((σ : ℂ) + (2 * t : ℂ) * Complex.I)‖)
      (nhdsWithin 1 (Ioi 1)) (nhds ‖toyLambdaF (1 + (2 * t : ℂ) * Complex.I)‖) := by
    have hP : Tendsto (fun σ : ℝ => (σ : ℂ) + (2 * t : ℂ) * Complex.I)
        (nhdsWithin 1 (Ioi 1)) (nhds (1 + (2 * t : ℂ) * Complex.I)) := by
      have hC : Continuous (fun σ : ℝ => (σ : ℂ) + (2 * t : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      have h1 : ((1 : ℝ) : ℂ) + (2 * t : ℂ) * Complex.I = 1 + (2 * t : ℂ) * Complex.I := by simp
      simpa [h1] using (hC.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact (toyLambdaF_analyticAt h2t_ne0 h2t_ne1).continuousAt.norm.tendsto.comp hP
  set cT := ‖toyLambdaF (1 + (t : ℂ) * Complex.I)‖ / 2
  set c2T := ‖toyLambdaF (1 + (2 * t : ℂ) * Complex.I)‖ / 2
  have hcT : 0 < cT := by dsimp [cT]; linarith
  have hc2T : 0 < c2T := by dsimp [c2T]; linarith
  have hEvT : ∀ᶠ σ : ℝ in nhdsWithin 1 (Ioi 1), cT < ‖toyLambdaF ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
    hPathT.eventually (Ioi_mem_nhds (by dsimp [cT]; linarith))
  have hEv2T : ∀ᶠ σ : ℝ in nhdsWithin 1 (Ioi 1), c2T < ‖toyLambdaF ((σ : ℂ) + (2 * t : ℂ) * Complex.I)‖ :=
    hPath2T.eventually (Ioi_mem_nhds (by dsimp [c2T]; linarith))
  set M := max 1 ((1 / (cT ^ 4 * c2T)) + 1)
  have hEvPole : ∀ᶠ σ : ℝ in nhdsWithin 1 (Ioi 1), M ≤ ‖toyLambdaF (σ : ℂ)‖ :=
    hPoleTop.eventually (eventually_ge_atTop M)
  filter_upwards [hEvPole, hEvT, hEv2T] with σ hP hT h2T
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 1 / (cT ^ 4 * c2T) + 1 ≤ M := le_max_right _ _
  have hCube : M ≤ ‖toyLambdaF (σ : ℂ)‖ ^ 3 := by
    have hGe1 : 1 ≤ ‖toyLambdaF (σ : ℂ)‖ := le_trans hM1 hP
    have hSq : ‖toyLambdaF (σ : ℂ)‖ ≤ ‖toyLambdaF (σ : ℂ)‖ ^ 2 := by nlinarith
    have h3 : ‖toyLambdaF (σ : ℂ)‖ ≤ ‖toyLambdaF (σ : ℂ)‖ ^ 3 := by nlinarith
    exact le_trans hP h3
  have hT4 : cT ^ 4 ≤ ‖toyLambdaF ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 :=
    pow_le_pow_left₀ hcT.le hT.le 4
  have hDenPos : 0 < cT ^ 4 * c2T := mul_pos (pow_pos hcT 4) hc2T
  have hProdGe : M * (cT ^ 4 * c2T) ≤
      ‖toyLambdaF (σ : ℂ)‖ ^ 3 * ‖toyLambdaF ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
        ‖toyLambdaF ((σ : ℂ) + (2 * t : ℂ) * Complex.I)‖ := by
    have h1 : M * cT ^ 4 ≤
        ‖toyLambdaF (σ : ℂ)‖ ^ 3 * ‖toyLambdaF ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 :=
      mul_le_mul hCube hT4 (pow_nonneg hcT.le 4) (pow_nonneg (norm_nonneg _) 3)
    have h2 := mul_le_mul h1 h2T.le hc2T.le
      (mul_nonneg (pow_nonneg (norm_nonneg _) 3) (pow_nonneg (norm_nonneg _) 4))
    linarith [show M * cT ^ 4 * c2T = M * (cT ^ 4 * c2T) by ring]
  have hLow : 1 ≤ M * (cT ^ 4 * c2T) := by
    have hDiv : 1 / (cT ^ 4 * c2T) ≤ M := by linarith
    have := (div_le_iff₀ hDenPos).mp hDiv
    linarith
  linarith

private lemma orbitMatrixProd_one {G : Type*} [Group G] {Δ : Subgroup G} {n : ℕ}
    (a : G) (j : ℕ) (y : G ⧸ Δ) :
    orbitMatrixProd (fun _ : G ⧸ Δ => (1 : Matrix (Fin n) (Fin n) ℂ)) a j y = 1 := by
  induction j with
  | zero => rfl
  | succ k ih => simp [orbitMatrixProd, ih]

private noncomputable def toyCliffordTriv1 : CliffordOrbitContext zeroFieldPrime.Place where
  signTorus := trivSignTorus
  frobLabel := fun _ => (1 : Unit)
  numOrbits := 1
  stab := fun _ => ⊤
  instDecMemStab := fun _ _ => isTrue (Subgroup.mem_top _)
  lam := fun _ => PUnit.unit
  hStabSub := fun _ _ _ => rfl
  nLift := fun _ => Fin.elim0
  hNLiftMap := fun _ => rfl
  hNLiftSurv := fun _ i => Fin.elim0 i
  nonCMDim := fun _ => 1
  stepK := fun _ _ _ => 1
  stepH := fun _ _ _ => 1
  hStepKUnitary := fun _ _ _ => by simp
  conjMat := fun _ _ _ => 1
  conjMatInv := fun _ _ _ => 1
  hConjInv := fun _ _ _ => Matrix.mul_one 1
  hConjInv' := fun _ _ _ => Matrix.mul_one 1
  hStepConj := fun _ _ _ => by simp
  stepEK := fun _ _ _ => Fin.elim0
  stepEH := fun _ _ _ => Fin.elim0
  hStepEKUnit := fun _ _ _ i => Fin.elim0 i
  hStepEHUnit := fun _ _ _ i => Fin.elim0 i
  hFirstReturnCMAgree := fun _ _ _ i => Fin.elim0 i
  rhoDim := fun _ => 1
  rho := fun _ => { ρ := 1, hUnitary := fun _ => by simp }
  isTrivialBType := fun _ => True
  instDecTriv := fun _ => isTrue trivial

private lemma toyCliffordTriv1_invDimK : toyCliffordTriv1.invDimK = 1 := by
  dsimp only [CliffordOrbitContext.invDimK, toyCliffordTriv1]
  rw [Fin.sum_univ_one]
  simp only [↓reduceIte]
  let e : ((toyCliffordTriv1.rho (0 : Fin 1)).inducedFixedSubspace (toyCliffordTriv1.stab (0 : Fin 1))) ≃ₗ[ℂ]
      (Fin 1 → ℂ) :=
    { toFun := fun f => f.1 ()
      invFun := fun v => ⟨fun _ => v,
        ⟨fun _ _ => (Matrix.one_mulVec v).symm,
          fun _ _ => rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by apply Subtype.ext; funext x; cases x; rfl
      right_inv := fun _ => rfl }
  change Module.finrank ℂ ((toyCliffordTriv1.rho (0 : Fin 1)).inducedFixedSubspace
    (toyCliffordTriv1.stab (0 : Fin 1))) = 1
  rw [e.finrank_eq]
  exact Module.finrank_fin_fun ℂ

private lemma toyCliffordTriv1_invDimH : toyCliffordTriv1.invDimH = 1 := by
  dsimp only [CliffordOrbitContext.invDimH, toyCliffordTriv1]
  rw [Fin.sum_univ_one]
  simp only [↓reduceIte]
  have hFixed : (toyCliffordTriv1.rho (0 : Fin 1)).fixedSubspace = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v _
    change Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℂ) v = v
    exact Matrix.one_mulVec v
  change Module.finrank ℂ (toyCliffordTriv1.rho (0 : Fin 1)).fixedSubspace = 1
  rw [hFixed, finrank_top]
  exact Module.finrank_fin_fun ℂ

private lemma toyCliffordTriv1_traceK (v : zeroFieldPrime.Place) (j : ℕ) :
    toyCliffordTriv1.traceK v j = 1 := by
  dsimp only [CliffordOrbitContext.traceK, monomialCharacter, CliffordOrbitContext.fixedCoset,
    CliffordOrbitContext.cosetReturn, toyCliffordTriv1]
  rw [Fin.sum_univ_one]
  rw [Finset.sum_eq_single (1 : _)]
  · rw [dite_eq_left (Subgroup.mem_top _), orbitMatrixProd_one]
    simp [MonoidHom.one_apply]
  · intro y _ hy
    exfalso; apply hy
    exact Quotient.inductionOn' y fun x => by cases x; rfl
  · intro h; exact absurd (@Finset.mem_univ _ (Fintype.ofFinite _) _) h

private lemma toyCliffordTriv1_traceH (v : zeroFieldPrime.Place) (j : ℕ) :
    toyCliffordTriv1.traceH v j = 1 := by
  dsimp only [CliffordOrbitContext.traceH, monomialCharacter, CliffordOrbitContext.fixedCoset,
    CliffordOrbitContext.cosetReturn, toyCliffordTriv1]
  rw [Fin.sum_univ_one]
  rw [Finset.sum_eq_single (1 : _)]
  · rw [dite_eq_left (Subgroup.mem_top _), orbitMatrixProd_one]
    simp [MonoidHom.one_apply]
  · intro y _ hy
    exfalso; apply hy
    exact Quotient.inductionOn' y fun x => by cases x; rfl
  · intro h; exact absurd (@Finset.mem_univ _ (Fintype.ofFinite _) _) h

private noncomputable def toyPureTensorFor (w : ℤ) (hw : Even w)
    (fs : List RealMultiplicationFactor) : PureTensorComparisonContext where
  scope :=
    { baseFieldId := 0
      baseSignature := .totallyReal
      hBase := Or.inl rfl
      extFieldId := 0
      extSignature := .totallyReal
      factors := fs }
  parity := { w := w, V := ℂ, evenInvDim := 1 }
  G_alg := Unit
  M_space := ℂ
  Ind_space := ℂ
  actM := fun _ => LinearMap.id
  hActMOne := fun _ => rfl
  hActMMul := fun _ _ _ => rfl
  actInd := fun _ => LinearMap.id
  hActIndOne := fun _ => rfl
  hActIndMul := fun _ _ _ => rfl
  emb := LinearMap.id
  hEmbInj := Function.injective_id
  hEmbEquiv := fun _ _ => rfl
  hIndReductive := isCompletelyReducible_triv_C
  hFixedDimMatch := by
    have hTop : linearFixedSubspace (fun _ : Unit => (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) = ⊤ := by
      ext v; simp [linearFixedSubspace]
    rw [hTop, finrank_top]
    simp [expectedInvDim, hw, Module.finrank_self]
  complementField := zeroFieldPrime
  clifford := toyCliffordTriv1
  frobElemM := fun _ => ()
  hLocalTraceMatch := fun v j _ => by
    rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one, toyCliffordTriv1_traceK]
  hInvDimMatch := by
    rw [toyCliffordTriv1_invDimK]
    simp [expectedInvDim, hw]
  hComplementTrace := fun v j _ => by
    change (0 : ℂ) = toyCliffordTriv1.traceH v j - (toyCliffordTriv1.invDimH : ℂ)
    rw [toyCliffordTriv1_traceH, toyCliffordTriv1_invDimH]
    ring
  L_incomplete := fun _ => 1
  zeta_incomplete := fun _ => 1
  hZeta_mero := (analyticOnNhd_const (v := (1 : ℂ))).meromorphicOn
  hEulerAbsoluteConv := fun _ _ => by simp [zeroFieldPrime, zeroPrimeEstimate]

private def toyAutomorphy (S : CompletedPairScope) : SimultaneousAutomorphyContext where
  scope := S
  FieldId := Fin 3
  subField := (· ≤ ·)
  hSubRefl := fun _ => le_refl _
  hSubTrans := le_trans
  sigOf := fun i => if i = 0 then S.baseSignature else if i = 1 then S.twistSignature else .cm
  isGaloisOverQ := fun i => i = 2
  fieldF := 0
  fieldP := 1
  fieldY := 2
  fieldH' := 2
  hSigF := rfl
  hSigP := rfl
  hFP := by decide
  hPY := by decide
  hYH' := le_refl 2
  hYCM := rfl
  hH'CM := rfl
  hH'Galois := rfl
  p₁ := 3
  p₂ := 5
  hp₁_prime := by decide
  hp₂_prime := by decide
  hp_distinct := by decide
  unramifiedIn := fun _ _ => True
  splitsInB := fun _ => True
  splitsInBNor := fun _ => True
  hUnramY₁ := trivial
  hUnramY₂ := trivial
  hSplit₁ := trivial
  hSplit₂ := trivial
  hSplitToNormal := fun _ _ _ => trivial
  hUnramUpstairs := fun _ _ _ => trivial
  solvableDepth := fun _ => 1
  isSolvableBelow := fun _ => True
  hH'Solvable := trivial
  hasCuspidalRealization := fun _ => True
  hTopAutomorphy := fun _ _ _ _ _ _ _ _ => trivial
  chainAt := fun K _ _ _ i => if i.1 = 0 then 2 else K
  hChainStart := fun _ _ _ _ => rfl
  hChainEnd := fun _ _ _ _ => rfl
  hCyclicStep := fun _ _ _ _ _ _ _ => trivial

private lemma zmod2_bot_ne_top :
    (⊥ : Subgroup (Multiplicative (ZMod 2))) ≠ ⊤ := by
  intro hEq
  have hMem : Multiplicative.ofAdd (1 : ZMod 2) ∈ (⊥ : Subgroup (Multiplicative (ZMod 2))) := by
    rw [hEq]; trivial
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := Subgroup.mem_bot.mp hMem
  exact zmod2_one_ne h1.symm

private noncomputable def zmod2FixedField (J : Subgroup (Multiplicative (ZMod 2))) : Fin 3 := by
  classical exact if J = ⊤ then 0 else 2

private lemma zmod2FixedField_top : zmod2FixedField ⊤ = 0 := by
  unfold zmod2FixedField; classical simp

private lemma zmod2FixedField_bot : zmod2FixedField ⊥ = 2 := by
  unfold zmod2FixedField; classical simp

private lemma zmod2FixedField_anti {J₁ J₂ : Subgroup (Multiplicative (ZMod 2))}
    (hLe : J₁ ≤ J₂) : zmod2FixedField J₂ ≤ zmod2FixedField J₁ := by
  unfold zmod2FixedField
  classical
  by_cases h2 : J₂ = ⊤
  · simp [h2]
  · have h1 : J₁ ≠ ⊤ := fun hEq => h2 (top_unique (hEq ▸ hLe))
    simp [h2, h1]

private def toyScopeZeroZero : CompletedPairScope where
  baseFieldId := 0
  baseSignature := .totallyReal
  hBase := Or.inl rfl
  twistFieldId := 0
  twistSignature := .totallyReal
  hTwist := Or.inl rfl
  m := 0
  n := 0
  factor₁ := none
  factor₂ := none
  hFactor₁ := fun h => absurd h (Nat.not_lt_zero 0)
  hFactor₂ := fun h => absurd h (Nat.not_lt_zero 0)

private def toyRepZeroZero : PairRepresentationData where
  scope := toyScopeZeroZero
  isQuadTwist := False
  GalP := Unit
  GalP' := Unit
  resP := 1
  hResSurj := fun _ => ⟨(), rfl⟩
  δ := 1
  V_tau := ℂ
  τ_P := fun _ => LinearMap.id
  hTauOne := fun _ => rfl
  hTauMul := fun _ _ _ => rfl

private lemma toyRepZeroZero_invDim : toyRepZeroZero.invariantDim = 1 := by
  unfold PairRepresentationData.invariantDim PairRepresentationData.connectedPairingDim
    PairRepresentationData.twistHomDim
  have hSub : toyRepZeroZero.twistHomSubspace = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v _
    change v = (((1 : ℤ) ^ 0 : ℤ) : ℂ) • v
    simp
  rw [hSub, finrank_top]
  change (if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∨ False then 1 else 0) * Module.finrank ℂ ℂ = 1
  simp [Module.finrank_self]

private lemma zmod2_indChar_top_one
    {instF : Fintype ↥(⊤ : Subgroup (Multiplicative (ZMod 2)))}
    {instD : DecidablePred (· ∈ (⊤ : Subgroup (Multiplicative (ZMod 2))))}
    (g : Multiplicative (ZMod 2)) :
    (((Fintype.card (⊤ : Subgroup (Multiplicative (ZMod 2))) : ℂ)⁻¹) *
      ∑ x : Multiplicative (ZMod 2),
        if h : x⁻¹ * g * x ∈ (⊤ : Subgroup (Multiplicative (ZMod 2))) then
          ((1 : (⊤ : Subgroup (Multiplicative (ZMod 2))) →* ℂˣ) ⟨x⁻¹ * g * x, h⟩ : ℂ)
        else 0) = 1 := by
  have hTerm : ∀ x : Multiplicative (ZMod 2),
      (if h : x⁻¹ * g * x ∈ (⊤ : Subgroup (Multiplicative (ZMod 2))) then
        ((1 : (⊤ : Subgroup (Multiplicative (ZMod 2))) →* ℂˣ) ⟨x⁻¹ * g * x, h⟩ : ℂ)
      else 0) = 1 := fun x => by
    rw [dite_eq_left (Subgroup.mem_top _)]
    simp
  rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have hCardTop : Fintype.card (⊤ : Subgroup (Multiplicative (ZMod 2))) = 2 := by
    rw [Fintype.card_of_bijective (Subgroup.topEquiv.bijective)]
    simp [Fintype.card_multiplicative]
  have hCardG : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    simp [Fintype.card_multiplicative]
  rw [hCardTop, hCardG]
  norm_num

private noncomputable def toyCompletedZeroZero : CompletedLFunctionContext where
  rep := toyRepZeroZero
  automorphy := toyAutomorphy toyScopeZeroZero
  hAutomorphyScope := rfl
  brauer :=
    { GalH' := Multiplicative (ZMod 2)
      resH' := 1
      hResH'Surj := fun _ => ⟨1, rfl⟩
      fixedField := zmod2FixedField
      hFixedTop := zmod2FixedField_top
      hFixedBot := zmod2FixedField_bot
      hFixedAnti := zmod2FixedField_anti
      numFactors := 1
      d := ![1]
      subJ := fun _ => ⊤
      instDecMemJ := fun _ _ => isTrue (Subgroup.mem_top _)
      charJ := fun _ => 1
      hBrauerChar := fun g => by
        change LinearMap.trace ℂ ℂ LinearMap.id = _
        rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Int.cast_one, one_mul]
        exact (@zmod2_indChar_top_one _ (fun _ => isTrue (Subgroup.mem_top _)) g).symm
      hSolv := fun _ => trivial
      factor := ![toyLambdaF]
      factorDual := ![toyLambdaF]
      factorEps := ![toyEpsF]
      hFactorMero := fun b _ => by fin_cases b; exact toyLambdaF_mero
      hFactorDualMero := fun b _ => by fin_cases b; exact toyLambdaF_mero
      hFactorEpsUnit := fun b _ => by fin_cases b; exact toyEpsF_unit
      hFactorFuncEq := fun b _ u => by fin_cases b; exact toyLambdaF_funcEq u }
  comp := toyPureTensorFor 0 ⟨0, rfl⟩ []
  comp_dual := toyPureTensorFor 0 ⟨0, rfl⟩ []
  hCompBaseField := rfl
  hCompObsEqBaseField := rfl
  hCompDualBaseField := rfl
  hCompDualObsEqBaseField := rfl
  hCompBase := rfl
  hCompObsEqBase := rfl
  hCompDualBase := rfl
  hCompDualObsEqBase := rfl
  hCompWeight := rfl
  hCompDualWeight := rfl
  hCompFactor₁ := fun _ h => by simp [toyRepZeroZero, toyScopeZeroZero] at h
  hCompFactor₂ := fun _ h => by simp [toyRepZeroZero, toyScopeZeroZero] at h
  hCompDualFactor₁ := fun _ h => by simp [toyRepZeroZero, toyScopeZeroZero] at h
  hCompDualFactor₂ := fun _ h => by simp [toyRepZeroZero, toyScopeZeroZero] at h
  hCompInv := by
    change toyCliffordTriv1.invDimK = toyRepZeroZero.invariantDim
    rw [toyCliffordTriv1_invDimK, toyRepZeroZero_invDim]
  hCompDualInv := by
    change toyCliffordTriv1.invDimK = toyRepZeroZero.invariantDim
    rw [toyCliffordTriv1_invDimK, toyRepZeroZero_invDim]
  Λ_F := toyLambdaF
  ζ_F := toyLambdaF
  Γ_F := fun _ => 1
  ε_F := toyEpsF
  hΛ_F_mero := toyLambdaF_mero
  hζ_F_mero := toyLambdaF_mero
  hΓ_F_unit := ⟨differentiableOn_const 1, fun _ _ => one_ne_zero⟩
  hΛ_F_eq_Γζ := fun _ _ => by simp
  hε_F_unit := toyEpsF_unit
  hZetaFuncEq := toyLambdaF_funcEq
  hZetaOrdPole1 := toyLambdaF_pole1
  hZetaNoOtherPolesRight := fun u hGe h1 => by
    have h0 : u ≠ 0 := by intro h; rw [h] at hGe; norm_num at hGe
    exact (toyLambdaF_analyticAt h0 h1).meromorphicOrderAt_nonneg
  hZetaRightUnit := fun u hGt => by
    have h0 : u ≠ 0 := by intro h; rw [h] at hGt; norm_num at hGt
    have h1 : u ≠ 1 := by intro h; rw [h] at hGt; norm_num at hGt
    have hH : u ≠ (1 : ℂ) / 2 := by intro h; rw [h] at hGt; norm_num at hGt
    exact toyLambdaF_ord_zero h0 h1 hH
  hZetaOrdAnalyticBoundary := fun t ht => by
    have h0 : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num at this
    have h1 : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by intro h; have := congrArg Complex.im h; simp [ht] at this
    exact toyLambdaF_analyticAt h0 h1
  hZetaOrdTrigIneq := toyLambdaF_trigIneq
  hZetaOpenStripGRH := fun u h0 h1 hPos => by
    by_contra hNotHalf
    have hu0 : u ≠ 0 := by intro h; rw [h] at h0; norm_num at h0
    have hu1 : u ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
    have huH : u ≠ (1 : ℂ) / 2 := by intro h; apply hNotHalf; rw [h]; norm_num
    rw [toyLambdaF_ord_zero hu0 hu1 huH] at hPos
    exact lt_irrefl _ hPos
  hZetaNotIdentZero := fun u => by
    have hAt2 : meromorphicOrderAt toyLambdaF 2 ≠ ⊤ := by
      rw [toyLambdaF_ord_zero (by norm_num) (by norm_num) (by norm_num)]
      exact WithTop.coe_ne_top
    exact toyLambdaF_mero.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ (2 : ℂ)) (mem_univ u) hAt2
  q := fun _ => 1
  q_dual := fun _ => 1
  hq_unit := ⟨differentiableOn_const 1, fun _ _ => one_ne_zero⟩
  hq_dual_unit := ⟨differentiableOn_const 1, fun _ _ => one_ne_zero⟩
  hEulerLocalRatio := fun u hu => by
    have hu1 : (1 : ℝ) < u.re := hu
    have h0 : u ≠ 0 := by intro h; rw [h] at hu1; norm_num at hu1
    have h1 : u ≠ 1 := by intro h; rw [h] at hu1; norm_num at hu1
    have hH : u ≠ (1 : ℂ) / 2 := by intro h; rw [h] at hu1; norm_num at hu1
    have hNe : toyLambdaF u ≠ 0 := toyLambdaF_ne_zero h0 h1 hH
    rw [toyRepZeroZero_invDim]
    show (∏ b : Fin 1, (![toyLambdaF] b u) ^ (![(1 : ℤ)] b)) / (toyLambdaF u) ^ 1 =
      1 * Complex.exp ((toyPureTensorFor 0 ⟨0, rfl⟩ []).complementField.induced.logEulerLimit u)
    simp [toyPureTensorFor, zeroFieldPrime, zeroPrimeEstimate, div_self hNe]
  hEulerLocalRatioDual := fun u hu => by
    have hu1 : (1 : ℝ) < u.re := hu
    have h0 : u ≠ 0 := by intro h; rw [h] at hu1; norm_num at hu1
    have h1 : u ≠ 1 := by intro h; rw [h] at hu1; norm_num at hu1
    have hH : u ≠ (1 : ℂ) / 2 := by intro h; rw [h] at hu1; norm_num at hu1
    have hNe : toyLambdaF u ≠ 0 := toyLambdaF_ne_zero h0 h1 hH
    rw [toyRepZeroZero_invDim]
    show (∏ b : Fin 1, (![toyLambdaF] b u) ^ (![(1 : ℤ)] b)) / (toyLambdaF u) ^ 1 =
      1 * Complex.exp ((toyPureTensorFor 0 ⟨0, rfl⟩ []).complementField.induced.logEulerLimit u)
    simp [toyPureTensorFor, zeroFieldPrime, zeroPrimeEstimate, div_self hNe]
  hFejerInt := fun α z _ => by
    have hEq :
        (fun X : ℝ => Real.exp (-z * X) *
          ((toyPureTensorFor 0 ⟨0, rfl⟩ []).complementField.placeFejerRamp ∅ α X).re) = 0 := by
      funext X
      simp [toyPureTensorFor, FieldPrimeContext.placeFejerRamp, zeroFieldPrime]
    rw [hEq]
    exact integrableOn_zero
  hFejerSmallX := fun _ => ⟨0, le_refl 0, fun _ _ _ => by
    simp [toyPureTensorFor, FieldPrimeContext.placeFejerRamp, zeroFieldPrime]⟩
  hFejerLaplace := fun _ _ _ => by
    have hConst : (toyPureTensorFor 0 ⟨0, rfl⟩ []).normalizedUnit = fun _ => 1 := by
      funext z; simp [PureTensorComparisonContext.normalizedUnit, toyPureTensorFor, zeroFieldPrime, zeroPrimeEstimate]
    rw [hConst]
    simp [toyPureTensorFor, FieldPrimeContext.placeFejerRamp, zeroFieldPrime]

private def toyScopeTwoTwo : CompletedPairScope where
  baseFieldId := 0
  baseSignature := .totallyReal
  hBase := Or.inl rfl
  twistFieldId := 1
  twistSignature := .cm
  hTwist := Or.inr rfl
  m := 2
  n := 2
  factor₁ := some toyRMFactor
  factor₂ := some toyRMFactor
  hFactor₁ := fun _ => ⟨toyRMFactor, rfl, trivial⟩
  hFactor₂ := fun _ => ⟨toyRMFactor, rfl, trivial⟩

private def toyRepTwoTwo : PairRepresentationData where
  scope := toyScopeTwoTwo
  isQuadTwist := True
  GalP := Unit
  GalP' := Unit
  resP := 1
  hResSurj := fun _ => ⟨(), rfl⟩
  δ := 1
  V_tau := ℂ
  τ_P := fun _ => LinearMap.id
  hTauOne := fun _ => rfl
  hTauMul := fun _ _ _ => rfl

private lemma toyRepTwoTwo_invDim : toyRepTwoTwo.invariantDim = 1 := by
  unfold PairRepresentationData.invariantDim PairRepresentationData.connectedPairingDim
    PairRepresentationData.twistHomDim
  have hSub : toyRepTwoTwo.twistHomSubspace = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v _
    change v = (((1 : ℤ) ^ 2 : ℤ) : ℂ) • v
    simp
  rw [hSub, finrank_top]
  change (if (2 : ℕ) = 0 ∧ (2 : ℕ) = 0 ∨ (2 : ℕ) = 2 then 1 else 0) * Module.finrank ℂ ℂ = 1
  simp [Module.finrank_self]

private noncomputable def toyCompletedSignedBrauer : CompletedLFunctionContext where
  rep := toyRepTwoTwo
  automorphy := toyAutomorphy toyScopeTwoTwo
  hAutomorphyScope := rfl
  brauer :=
    { GalH' := Multiplicative (ZMod 2)
      resH' := 1
      hResH'Surj := fun _ => ⟨1, rfl⟩
      fixedField := zmod2FixedField
      hFixedTop := zmod2FixedField_top
      hFixedBot := zmod2FixedField_bot
      hFixedAnti := zmod2FixedField_anti
      numFactors := 2
      d := ![2, -1]
      subJ := fun _ => ⊤
      instDecMemJ := fun _ _ => isTrue (Subgroup.mem_top _)
      charJ := fun _ => 1
      hBrauerChar := fun g => by
        change LinearMap.trace ℂ ℂ LinearMap.id = _
        rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [@zmod2_indChar_top_one _ (fun _ => isTrue (Subgroup.mem_top _)) g]
        norm_num
      hSolv := fun _ => trivial
      factor := ![toyLambdaF, toyLambdaF]
      factorDual := ![toyLambdaF, toyLambdaF]
      factorEps := ![toyEpsF, toyEpsF]
      hFactorMero := fun b _ => by fin_cases b <;> exact toyLambdaF_mero
      hFactorDualMero := fun b _ => by fin_cases b <;> exact toyLambdaF_mero
      hFactorEpsUnit := fun b _ => by fin_cases b <;> exact toyEpsF_unit
      hFactorFuncEq := fun b _ u => by fin_cases b <;> exact toyLambdaF_funcEq u }
  comp := toyPureTensorFor 4 ⟨2, rfl⟩ [toyRMFactor]
  comp_dual := toyPureTensorFor 4 ⟨2, rfl⟩ [toyRMFactor]
  hCompBaseField := rfl
  hCompObsEqBaseField := rfl
  hCompDualBaseField := rfl
  hCompDualObsEqBaseField := rfl
  hCompBase := rfl
  hCompObsEqBase := rfl
  hCompDualBase := rfl
  hCompDualObsEqBase := rfl
  hCompWeight := rfl
  hCompDualWeight := rfl
  hCompFactor₁ := fun A₁ h => by
    have hEq : A₁ = toyRMFactor := Option.some.inj h.symm
    subst hEq; simp [toyPureTensorFor]
  hCompFactor₂ := fun A₂ h => by
    have hEq : A₂ = toyRMFactor := Option.some.inj h.symm
    subst hEq; simp [toyPureTensorFor]
  hCompDualFactor₁ := fun A₁ h => by
    have hEq : A₁ = toyRMFactor := Option.some.inj h.symm
    subst hEq; simp [toyPureTensorFor]
  hCompDualFactor₂ := fun A₂ h => by
    have hEq : A₂ = toyRMFactor := Option.some.inj h.symm
    subst hEq; simp [toyPureTensorFor]
  hCompInv := by
    change toyCliffordTriv1.invDimK = toyRepTwoTwo.invariantDim
    rw [toyCliffordTriv1_invDimK, toyRepTwoTwo_invDim]
  hCompDualInv := by
    change toyCliffordTriv1.invDimK = toyRepTwoTwo.invariantDim
    rw [toyCliffordTriv1_invDimK, toyRepTwoTwo_invDim]
  Λ_F := toyLambdaF
  ζ_F := toyLambdaF
  Γ_F := fun _ => 1
  ε_F := toyEpsF
  hΛ_F_mero := toyLambdaF_mero
  hζ_F_mero := toyLambdaF_mero
  hΓ_F_unit := ⟨differentiableOn_const 1, fun _ _ => one_ne_zero⟩
  hΛ_F_eq_Γζ := fun _ _ => by simp
  hε_F_unit := toyEpsF_unit
  hZetaFuncEq := toyLambdaF_funcEq
  hZetaOrdPole1 := toyLambdaF_pole1
  hZetaNoOtherPolesRight := toyCompletedZeroZero.hZetaNoOtherPolesRight
  hZetaRightUnit := toyCompletedZeroZero.hZetaRightUnit
  hZetaOrdAnalyticBoundary := toyCompletedZeroZero.hZetaOrdAnalyticBoundary
  hZetaOrdTrigIneq := toyLambdaF_trigIneq
  hZetaOpenStripGRH := toyCompletedZeroZero.hZetaOpenStripGRH
  hZetaNotIdentZero := toyCompletedZeroZero.hZetaNotIdentZero
  q := fun _ => 1
  q_dual := fun _ => 1
  hq_unit := ⟨differentiableOn_const 1, fun _ _ => one_ne_zero⟩
  hq_dual_unit := ⟨differentiableOn_const 1, fun _ _ => one_ne_zero⟩
  hEulerLocalRatio := fun u hu => by
    have hu1 : (1 : ℝ) < u.re := hu
    have h0 : u ≠ 0 := by intro h; rw [h] at hu1; norm_num at hu1
    have h1 : u ≠ 1 := by intro h; rw [h] at hu1; norm_num at hu1
    have hH : u ≠ (1 : ℂ) / 2 := by intro h; rw [h] at hu1; norm_num at hu1
    have hNe : toyLambdaF u ≠ 0 := toyLambdaF_ne_zero h0 h1 hH
    rw [toyRepTwoTwo_invDim]
    show (∏ b : Fin 2, (![toyLambdaF, toyLambdaF] b u) ^ (![(2 : ℤ), -1] b)) / (toyLambdaF u) ^ 1 =
      1 * Complex.exp ((toyPureTensorFor 4 ⟨2, rfl⟩ [toyRMFactor]).complementField.induced.logEulerLimit u)
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zpow_two, zpow_neg_one, pow_one, toyPureTensorFor, zeroFieldPrime, zeroPrimeEstimate,
      Complex.exp_zero, mul_one]
    field_simp [hNe]
  hEulerLocalRatioDual := fun u hu => by
    have hu1 : (1 : ℝ) < u.re := hu
    have h0 : u ≠ 0 := by intro h; rw [h] at hu1; norm_num at hu1
    have h1 : u ≠ 1 := by intro h; rw [h] at hu1; norm_num at hu1
    have hH : u ≠ (1 : ℂ) / 2 := by intro h; rw [h] at hu1; norm_num at hu1
    have hNe : toyLambdaF u ≠ 0 := toyLambdaF_ne_zero h0 h1 hH
    rw [toyRepTwoTwo_invDim]
    show (∏ b : Fin 2, (![toyLambdaF, toyLambdaF] b u) ^ (![(2 : ℤ), -1] b)) / (toyLambdaF u) ^ 1 =
      1 * Complex.exp ((toyPureTensorFor 4 ⟨2, rfl⟩ [toyRMFactor]).complementField.induced.logEulerLimit u)
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zpow_two, zpow_neg_one, pow_one, toyPureTensorFor, zeroFieldPrime, zeroPrimeEstimate,
      Complex.exp_zero, mul_one]
    field_simp [hNe]
  hFejerInt := fun α z _ => by
    have hEq :
        (fun X : ℝ => Real.exp (-z * X) *
          ((toyPureTensorFor 4 ⟨2, rfl⟩ [toyRMFactor]).complementField.placeFejerRamp ∅ α X).re) = 0 := by
      funext X
      simp [toyPureTensorFor, FieldPrimeContext.placeFejerRamp, zeroFieldPrime]
    rw [hEq]
    exact integrableOn_zero
  hFejerSmallX := fun _ => ⟨0, le_refl 0, fun _ _ _ => by
    simp [toyPureTensorFor, FieldPrimeContext.placeFejerRamp, zeroFieldPrime]⟩
  hFejerLaplace := fun _ _ _ => by
    have hConst : (toyPureTensorFor 4 ⟨2, rfl⟩ [toyRMFactor]).normalizedUnit = fun _ => 1 := by
      funext z; simp [PureTensorComparisonContext.normalizedUnit, toyPureTensorFor, zeroFieldPrime, zeroPrimeEstimate]
    rw [hConst]
    simp [toyPureTensorFor, FieldPrimeContext.placeFejerRamp, zeroFieldPrime]

private lemma toyCompletedZeroZero_props :
    toyCompletedZeroZero.rep.scope.m = 0 ∧
    toyCompletedZeroZero.rep.scope.n = 0 ∧
    toyCompletedZeroZero.rep.scope.factor₁ = none ∧
    toyCompletedZeroZero.rep.scope.factor₂ = none ∧
    toyCompletedZeroZero.rep.invariantDim = 1 ∧
    toyCompletedZeroZero.ε_F 2 ≠ 1 ∧
    (0 : WithTop ℤ) < meromorphicOrderAt toyCompletedZeroZero.Λ_F ((1 : ℂ) / 2) ∧
    toyCompletedZeroZero.continuedQuotient ((1 : ℂ) / 2) = 1 := by
  have hCont : toyCompletedZeroZero.continuedQuotient ((1 : ℂ) / 2) = 1 := by
    have hQ_mero : MeromorphicOn toyCompletedZeroZero.rawQuotient Set.univ := by
      unfold CompletedLFunctionContext.rawQuotient
      have hΛ_mero : MeromorphicOn toyCompletedZeroZero.brauer.Λ Set.univ := by
        unfold BrauerProductData.Λ
        exact MeromorphicOn.fun_prod fun b _ =>
          (toyCompletedZeroZero.brauer.hFactorMero b trivial).zpow _
      exact hΛ_mero.div (toyLambdaF_mero.pow _)
    have hEq1 : toyCompletedZeroZero.rawQuotient =ᶠ[nhdsWithin ((1 : ℂ) / 2) {((1 : ℂ) / 2)}ᶜ]
        (fun _ : ℂ => (1 : ℂ)) := by
      have hEvNe := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
        (toyLambdaF_mero ((1 : ℂ) / 2) (mem_univ _))).mp
        (toyCompletedZeroZero.hZetaNotIdentZero ((1 : ℂ) / 2))
      filter_upwards [hEvNe] with z hz
      change (∏ b : Fin 1, (![toyLambdaF] b z) ^ (![(1 : ℤ)] b)) /
        (toyLambdaF z) ^ toyRepZeroZero.invariantDim = 1
      rw [toyRepZeroZero_invDim]
      simp [div_self hz]
    have hNFAt : toMeromorphicNFAt toyCompletedZeroZero.rawQuotient ((1 : ℂ) / 2) =ᶠ[nhds ((1 : ℂ) / 2)]
        (fun _ : ℂ => (1 : ℂ)) := by
      have h1 : toMeromorphicNFAt (fun _ : ℂ => (1 : ℂ)) ((1 : ℂ) / 2) = (fun _ : ℂ => (1 : ℂ)) :=
        toMeromorphicNFAt_eq_self.mpr (analyticAt_const (v := (1 : ℂ))).meromorphicNFAt
      have hCon := toMeromorphicNFAt_eventuallyEq_nhds_congr hEq1
      rwa [h1] at hCon
    change toMeromorphicNFOn toyCompletedZeroZero.rawQuotient Set.univ ((1 : ℂ) / 2) = 1
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hQ_mero (mem_univ _)]
    exact hNFAt.self_of_nhds
  exact ⟨rfl, rfl, rfl, rfl, toyRepZeroZero_invDim, toyEpsF_at_two_ne_one, toyLambdaF_ord_half, hCont⟩

private lemma toyCompletedSignedBrauer_props :
    toyCompletedSignedBrauer.rep.scope.m = 2 ∧
    toyCompletedSignedBrauer.rep.scope.n = 2 ∧
    toyCompletedSignedBrauer.rep.invariantDim = 1 ∧
    ∃ b, toyCompletedSignedBrauer.brauer.d b < 0 ∧
      toyCompletedSignedBrauer.brauer.factor b 2 ≠ toyCompletedSignedBrauer.brauer.factor b 3 := by
  refine ⟨rfl, rfl, toyRepTwoTwo_invDim, ?_⟩
  refine ⟨⟨1, by change 1 < 2; decide⟩, ?_, ?_⟩
  · change (![(2 : ℤ), -1] ⟨1, by decide⟩) < 0; decide
  · simp only [toyCompletedSignedBrauer]
    exact toyLambdaF_two_ne_three

/-! ### Main Synthetic Non-Vacuity Stress Witness Theorem (Selected Records) -/

theorem non_vacuity_stress_witnesses_proof :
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨witnessSplitCrossing, ?_⟩
    intro h
    exact one_ne_zero (Multiplicative.ofAdd.injective h)
  · exact ⟨witnessMeasurement, witnessMeasurement_card, witnessMeasurement_residueDeg⟩
  · exact ⟨witnessFairSignPrime, witnessFairSignPrime_props⟩
  · exact ⟨witnessSignTorus, witnessSignTorus_props⟩
  · exact ⟨witnessJSTNonempty, witnessJSTEmpty, witnessJST_props⟩
  · exact ⟨witnessRankDrop, witnessRankDrop_ranks⟩
  · exact ⟨witnessMixedDeltaRep, witnessMixedDeltaRep_props⟩
  · exact ⟨witnessNegOddPureTensor, rfl⟩
  · exact ⟨toyCompletedZeroZero, toyCompletedZeroZero_props⟩
  · exact ⟨toyCompletedSignedBrauer, toyCompletedSignedBrauer_props⟩

end RMSatoTate.Proofs
