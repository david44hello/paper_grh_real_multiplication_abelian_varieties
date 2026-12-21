-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import RMSatoTate.Defs.Analytic
public import RMSatoTate.Defs.Core
public import RMSatoTate.Defs.Scope

/-!
# Paper-Level Application Contexts and Derived Reductions

This module formalizes the paper-level applications connecting the general reductions in
`RMSatoTate.Defs.Core` and `RMSatoTate.Defs.Analytic` directly to each other and to the
paper's cited outside inputs:

1. **Section 2.2 (`ExpectationSpace`, `ManyIntervalProfileContext`):** Expected-cost,
   independent-band, random-prefix-retained multi-interval profile construction across
   `⌊X / bandLen⌋₊ + 1` short bands of length `bandLen < log 2` over a general positive
   normalized linear expectation space (admitting continuous random prefix draws and
   outcome-dependent cuts): combines per-outcome `(pr:area)`, per-outcome submodular
   partition splitting (`(pr:split)`), per-band expected base-profile cost
   (Theorem 2.2 proof, Section 2), distinct-band independence with same-band exponential-cancellation
   covariance `O(X)`, independent prefix survival (`4 e^{-T/2} · (e^{-(t-T)/2}/2)`), and the
   full `2 d²` Re/Im entry-sum expansion (summed before replacing Haar integration by a frame)
   collapsing via complex unitary trace equality before modulation to `(canonicalFejerRamp ...).re`,
   deriving all five Theorem 2.2 conclusions.
2. **Corollary 2.3 (`inducedFrobTrace`, `CosetOrbitPartition`, `fixedOrthComplement`):**
   Works for an arbitrary (possibly infinite compact) ambient group `G` with `[Finite (G ⧸ GD)]`.
3. **Lemma 3.2 (`MonodromyImageAndTorusContext`):** Acyclic (upstream of Theorem 3.4):
   derives `Sym^4` pole order at `u = 1` directly from Corollary 2.3 (`FieldPrimeContext`)
   on the measured `Sym^4` complement and its Euler-product factorization on `Re u > 1`,
   eliminates finite and `N(T)` subgroups of `SU(2)`, and proves `annMeasured n ↔ resT n = 0`
   in the paper's exact direction.
4. **Theorem 3.5 (`AllRepJointSatoTateContext`):** Uses Peter--Weyl exact finite decomposition
   for EVERY continuous finite-dimensional unitary representation `U` and DERIVES the
   pointwise trace-minus-invariant identity AND `hAllCharSum` / `hTrivFieldSum` from actual
   `PureTensorComparisonContext` instances (`repComp j i`, `trivComp i`) via Theorem 3.4
   (`clifford_orbit_power_trace_match` + `hComplementTrace`).
5. **Theorem 3.6 (`LabeledCopyDescentContext`):** Unifies the graded `ℚ`-algebra cohomology
   ring `A` (`H d ≤ A`, central Lefschetz `(1,1)` divisor classes) with the `IsogenyGaloisDescent`
   data on the SAME object: DERIVES `hAltToLefschetz` via innermost-arc induction on
   `cupTensor`, proves `AlgY (2 * j) = ⊤` and `rationalCycleSubspace = tateSubspace`, and
   proves `finrank_K (rationalCycleSubspace ⊗_ℚ K) = finrank_ℚ tateSubspace`.
6. **Remark 4.2 (`sl2DiagInvSubspace`, `sl2ProdInvSubspace`):** Derives `connectedPairingDim`
   directly from the Lie algebra `sl₂` and `sl₂ × sl₂` actions on `Sym^m(ℂ²) ⊗ Sym^n(ℂ²)`.
7. **Lemma 4.3 & Theorem 4.1 (`CommonCMFieldConstruction`, `BrauerComplementTransferContext`):**
   Constructs `H' = Y · B^{nor}` containing both `P` and `B^{nor}`, binds `brauer` to that
   same construction, accounts for the omitted-Euler-factor unit `R_S` in both original and
   dual ratios, derives the Fejér ramp bound directly from Corollary 2.3 (NO `hCor23RampBound`
   premise!), proves the general termwise Fejér--Laplace transform for arbitrary real-multiplication
   coefficients, and specializes the FULL 12-conjunct `theorem_4_1_completed_grh` directly onto
   this unified context.
-/

@[expose] public section

open scoped BigOperators Topology Matrix
open Filter MeasureTheory Set

namespace RMSatoTate.Defs

/-! ### 1. Section 2.2: Expected-Cost Independent-Band Prefix-Retention Profile Application -/

/-- Oscillating real or imaginary matrix-entry signal `Re(e^{-i α t} U(g)_{r, s})`
(`isIm = false`) or `Im(e^{-i α t} U(g)_{r, s})` (`isIm = true`). -/
noncomputable def entrySignal {H : Type*} [Group H] {d : ℕ} (U : UnitaryMatrixRep H d)
    (r s : Fin d) (isIm : Bool) (α t : ℝ) (g : H) : ℝ :=
  let z : ℂ := Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ)) * U.ρ g r s
  if isIm then z.im else z.re

/-- Left endpoint `T_k = k * bandLen` of the short band containing `t ≥ 0`. -/
noncomputable def bandStart (bandLen t : ℝ) : ℝ :=
  (⌊t / bandLen⌋₊ : ℝ) * bandLen

/-- Mean profile density on band `[T, T + bandLen)` at time `t` obtained by multiplying the
local affine-mixture mean `4 e^{-T/2} (1/2 + (η/4) a)` by the independent random-prefix
survival probability `e^{-(t - T)/2} / 2`, which simplifies identically to
`e^{-t/2} (1 + (η/2) a)`. -/
noncomputable def prefixRetainedDensity (T η a t : ℝ) : ℝ :=
  (4 * Real.exp (-T / 2)) * (Real.exp (-(t - T) / 2) / 2) * (1 / 2 + (η / 4) * a)

/-- Positive normalized linear expectation on a predicate of integrable real observables over
an arbitrary (possibly continuous/uncountable) probability space `Ω`, covering continuous
random-prefix draws and affine-level mixtures directly (as well as finite laws). -/
structure ExpectationSpace where
  Ω : Type
  isInt : (Ω → ℝ) → Prop
  expect : (Ω → ℝ) → ℝ
  hIntConst : ∀ c : ℝ, isInt (fun _ => c)
  hIntAdd : ∀ f g, isInt f → isInt g → isInt (fun ω => f ω + g ω)
  hIntSmul : ∀ (c : ℝ) f, isInt f → isInt (fun ω => c * f ω)
  hExpectConst : ∀ c : ℝ, expect (fun _ => c) = c
  hExpectAdd : ∀ f g, isInt f → isInt g →
    expect (fun ω => f ω + g ω) = expect f + expect g
  hExpectSmul : ∀ (c : ℝ) f, isInt f →
    expect (fun ω => c * f ω) = c * expect f
  hExpectMono : ∀ f g, isInt f → isInt g → (∀ ω, f ω ≤ g ω) → expect f ≤ expect g

/-- Expected-cost, independent-band, random-prefix-retained multi-interval profile context
(Section 2.2):
- Partitions `(0, X)` into `⌊X / bandLen⌋₊ + 1` consecutive short bands of length
  `0 < bandLen < log 2` so every prime-power lag `j log p ≥ log 2` joins distinct bands.
- Uses a general `ExpectationSpace` `probSpace α X` (admitting continuous random-prefix
  survival `e^{-(t-T)/2}/2` and outcome-dependent subinterval cuts) with per-band **expected**
  base-profile cost `≤ C_base` (not uniform per outcome) and expected slot cost
  `≤ C_slot log(2 + |α|)`.
- Applies per-outcome `(pr:area)` and per-outcome submodular splitting `(pr:split)` for each
  `(r, s, σ)`, derives the `O(X)` same-band covariance bound via distinct-band independence
  and exponential envelopes `C_m e^{-T_k/2}`, `C_M e^{T_k/2}`, and sums over all `2 d²`
  real/imaginary entries on BOTH sides before evaluating at any frame `frameBase p h` (since
  only the full `2 d²` sum is frame-independent by unitarity!), collapsing via phase
  cancellation and complex unitary trace equality before modulation into
  `(canonicalFejerRamp ...).re` to derive all five conclusions of Theorem 2.2. -/
structure ManyIntervalProfileContext where
  isRetainedPrime : ℕ → Prop
  [instDecRetained : DecidablePred isRetainedPrime]
  H : Type
  [instGroupH : Group H]
  d : ℕ
  U : UnitaryMatrixRep H d
  hNoInv : U.fixedSubspace = ⊥
  supp : ℕ → Finset H
  prob : ℕ → H → ℝ
  hProbNonneg : ∀ p h, 0 ≤ prob p h
  hProbSum : ∀ p, (∑ h ∈ supp p, prob p h) = 1
  /-- Local affine-test amplitude `η > 0`; independent prefix retention yields effective
  amplitude `ε = η / 2`. -/
  eta : ℝ
  hEtaPos : 0 < eta
  /-- Short band length `0 < bandLen < log 2` forcing every lag `j log p ≥ log 2` across
  distinct bands. -/
  bandLen : ℝ
  hBandLenPos : 0 < bandLen
  hBandLenLtLog2 : bandLen < Real.log 2
  /-- Positive normalized linear expectation space `(Ω, isInt, expect)` at `(α, X)` for the
  independent-band affine-test and continuous random-prefix draws. -/
  probSpace : ℝ → ℝ → ExpectationSpace
  /-- Distributive lattice of profiles with submodular cost. -/
  Profile : Type
  [instDistLat : DistribLattice Profile]
  [instOrderBot : OrderBot Profile]
  submod : SubmodularCost Profile
  /-- Per-band random profile draw for each `(r, s, σ)` (`false` = Re, `true` = Im), band
  `k : Fin (⌊X / bandLen⌋₊ + 1)`, and outcome `ω`. -/
  bandProfile : ∀ α X, Fin d → Fin d → Bool → Fin (⌊X / bandLen⌋₊ + 1) →
    (probSpace α X).Ω → Profile
  /-- Outcome-dependent finite refinement of band `k` into pairwise disjoint subinterval slots
  (phase cuts, random prefix cut at outcome `ω`, and cutoff at `X`). -/
  numCuts : ∀ α X, Fin d → Fin d → Bool → Fin (⌊X / bandLen⌋₊ + 1) → (probSpace α X).Ω → ℕ
  cutSlot : ∀ α X r s σ (k : Fin (⌊X / bandLen⌋₊ + 1)) (ω : (probSpace α X).Ω),
    Fin (numCuts α X r s σ k ω) → Profile
  hCutSlotDisj : ∀ α X r s σ k ω,
    Pairwise (fun i j => cutSlot α X r s σ k ω i ⊓ cutSlot α X r s σ k ω j = ⊥)
  /-- Per-band EXPECTED base-profile cost bound (expected over `probSpace α X`, not uniform
  per outcome). -/
  C_base : ℝ
  hBaseNonneg : 0 ≤ C_base
  hIntBandBaseCost : ∀ α X r s σ (k : Fin (⌊X / bandLen⌋₊ + 1)), 1 ≤ X →
    (probSpace α X).isInt (fun ω => submod.cost (bandProfile α X r s σ k ω))
  hBandBaseExpCost : ∀ α X r s σ (k : Fin (⌊X / bandLen⌋₊ + 1)), 1 ≤ X →
    (probSpace α X).expect (fun ω => submod.cost (bandProfile α X r s σ k ω)) ≤ C_base
  /-- Per-band expected subinterval slot cost sum bound and integrability of cut costs. -/
  C_slot : ℝ
  hSlotNonneg : 0 ≤ C_slot
  hIntBandSlotsCost : ∀ α X r s σ (k : Fin (⌊X / bandLen⌋₊ + 1)), 1 ≤ X →
    (probSpace α X).isInt (fun ω =>
      ∑ j : Fin (numCuts α X r s σ k ω), submod.cost (cutSlot α X r s σ k ω j))
  hIntBandCutCost : ∀ α X r s σ (k : Fin (⌊X / bandLen⌋₊ + 1)), 1 ≤ X →
    (probSpace α X).isInt (fun ω =>
      ∑ j : Fin (numCuts α X r s σ k ω),
        submod.cost (bandProfile α X r s σ k ω ⊓ cutSlot α X r s σ k ω j))
  hBandSlotsExpCost : ∀ α X r s σ (k : Fin (⌊X / bandLen⌋₊ + 1)), 1 ≤ X →
    (probSpace α X).expect (fun ω =>
      ∑ j : Fin (numCuts α X r s σ k ω), submod.cost (cutSlot α X r s σ k ω j)) ≤
      C_slot * Real.log (2 + |α|)
  /-- Per-band nonnegative random mass and moment with exponential envelopes
  `C_m e^{-T_k/2}` and `C_M e^{T_k/2}`. -/
  bandMass : ∀ α X, Fin d → Fin d → Bool → Fin (⌊X / bandLen⌋₊ + 1) →
    (probSpace α X).Ω → ℝ
  bandMoment : ∀ α X, Fin d → Fin d → Bool → Fin (⌊X / bandLen⌋₊ + 1) →
    (probSpace α X).Ω → ℝ
  C_m : ℝ
  C_M : ℝ
  hCmNonneg : 0 ≤ C_m
  hCMNonneg : 0 ≤ C_M
  hBandMassNonneg : ∀ α X r s σ k ω, 0 ≤ bandMass α X r s σ k ω
  hBandMomentNonneg : ∀ α X r s σ k ω, 0 ≤ bandMoment α X r s σ k ω
  hIntBandMass : ∀ α X r s σ (k : Fin (⌊X / bandLen⌋₊ + 1)), 1 ≤ X →
    (probSpace α X).isInt (fun ω => bandMass α X r s σ k ω)
  hIntBandMoment : ∀ α X r s σ (k : Fin (⌊X / bandLen⌋₊ + 1)), 1 ≤ X →
    (probSpace α X).isInt (fun ω => bandMoment α X r s σ k ω)
  hIntBandProd : ∀ α X r s σ (k₁ k₂ : Fin (⌊X / bandLen⌋₊ + 1)), 1 ≤ X →
    (probSpace α X).isInt (fun ω => bandMass α X r s σ k₁ ω * bandMoment α X r s σ k₂ ω)
  hBandMassBound : ∀ α X r s σ (k : Fin (⌊X / bandLen⌋₊ + 1)) ω, 1 ≤ X →
    bandMass α X r s σ k ω ≤ C_m * Real.exp (-((k : ℝ) * bandLen) / 2)
  hBandMomentBound : ∀ α X r s σ (k : Fin (⌊X / bandLen⌋₊ + 1)) ω, 1 ≤ X →
    bandMoment α X r s σ k ω ≤ C_M * Real.exp (((k : ℝ) * bandLen) / 2)
  /-- Independence across distinct bands `k₁ ≠ k₂`: the expected product of band `k₁` mass
  and band `k₂` moment factors. -/
  hBandIndep : ∀ α X r s σ (k₁ k₂ : Fin (⌊X / bandLen⌋₊ + 1)), 1 ≤ X → k₁ ≠ k₂ →
    (probSpace α X).expect (fun ω => bandMass α X r s σ k₁ ω * bandMoment α X r s σ k₂ ω) =
      (probSpace α X).expect (fun ω => bandMass α X r s σ k₁ ω) *
        (probSpace α X).expect (fun ω => bandMoment α X r s σ k₂ ω)
  /-- Baseline scalar profile `P_0 = 1_{(0,X)} e^{-t/2}` mass, moment, and correlation,
  satisfying the scalar rectangle estimate `m(P_0) M(P_0) - R(P_0) ≤ C_scalar * X`. -/
  baseMass : ℝ → ℝ
  baseMoment : ℝ → ℝ
  baseR0 : ℝ → ℝ
  C_scalar : ℝ
  hScalarNonneg : 0 ≤ C_scalar
  hScalarRect : ∀ X, 1 ≤ X → baseMass X * baseMoment X - baseR0 X ≤ C_scalar * X
  /-- Mean mass and moment equal the baseline `m(P_0)` and `M(P_0)` under `U^H = 0`. -/
  hMeanMassEq : U.fixedSubspace = ⊥ → ∀ α X r s σ, 1 ≤ X →
    (∑ k : Fin (⌊X / bandLen⌋₊ + 1),
      (probSpace α X).expect (fun ω => bandMass α X r s σ k ω)) = baseMass X
  hMeanMomentEq : U.fixedSubspace = ⊥ → ∀ α X r s σ, 1 ≤ X →
    (∑ k : Fin (⌊X / bandLen⌋₊ + 1),
      (probSpace α X).expect (fun ω => bandMoment α X r s σ k ω)) = baseMoment X
  /-- Per-outcome forward-shift lag correlation satisfying the per-outcome area inequality. -/
  outcomeR : ∀ α X, Fin d → Fin d → Bool → (probSpace α X).Ω → ℝ
  hIntOutcomeR : ∀ α X r s σ, 1 ≤ X → (probSpace α X).isInt (outcomeR α X r s σ)
  hOutcomeAreaIneq : ∀ α X r s σ ω, 1 ≤ X →
    outcomeR α X r s σ ω ≤
      (∑ k : Fin (⌊X / bandLen⌋₊ + 1), bandMass α X r s σ k ω) *
        (∑ k : Fin (⌊X / bandLen⌋₊ + 1), bandMoment α X r s σ k ω) +
      ∑ k : Fin (⌊X / bandLen⌋₊ + 1), ∑ j : Fin (numCuts α X r s σ k ω),
        submod.cost (bandProfile α X r s σ k ω ⊓ cutSlot α X r s σ k ω j)
  /-- Arbitrary frame base element `frameBase p h ∈ H` for the frame-independent `2 d²` sum. -/
  frameBase : ℕ → H → H
  /-- Linear cross-term between the baseline `P_0` and oscillating perturbation `A`
  (vanishes under `U^H = 0`). -/
  profileLin : ℝ → ℝ → Fin d → Fin d → Bool → ℝ
  hLinZero : U.fixedSubspace = ⊥ → ∀ α X r s σ, 1 ≤ X → profileLin α X r s σ = 0
  /-- Because `bandLen < log 2`, every lag `l = j log p ≥ log 2` joins distinct independent
  bands; summing over all `2 d²` real/imaginary matrix entries `(r, s, σ)` makes the Haar
  average over `H` frame-independent by unitarity, so the summed expected correlation equals
  `2 d²` times `baseR0 X` plus the linear term (vanishing under `U^H = 0`) plus the summed
  prefix-retained quadratic correlation at any frame `frameBase p h`. -/
  hSumOutcomeExpectExpand : ∀ α X, 1 ≤ X →
    (∑ r : Fin d, ∑ s : Fin d, ∑ σ : Bool, (probSpace α X).expect (outcomeR α X r s σ)) =
      (2 * (d : ℝ) ^ 2) * baseR0 X +
        2 * (eta / 2) * (∑ r : Fin d, ∑ s : Fin d, ∑ σ : Bool, profileLin α X r s σ) +
        ∑ r : Fin d, ∑ s : Fin d, ∑ σ : Bool,
          ∑ p ∈ retainedPrimesLe isRetainedPrime ⌊Real.exp X⌋₊,
            ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
              if (j : ℝ) * Real.log (p : ℝ) < X then
                Real.log (p : ℝ) *
                  ∑ h ∈ supp p, prob p h *
                    ∫ t in (0 : ℝ)..(X - (j : ℝ) * Real.log (p : ℝ)),
                      Real.exp t *
                        (prefixRetainedDensity (bandStart bandLen t) eta
                            (entrySignal U r s σ α t (frameBase p h)) t -
                         prefixRetainedDensity (bandStart bandLen t) eta 0 t) *
                        (prefixRetainedDensity
                            (bandStart bandLen (t + (j : ℝ) * Real.log (p : ℝ))) eta
                            (entrySignal U r s σ α (t + (j : ℝ) * Real.log (p : ℝ))
                              (frameBase p h * h ^ j))
                            (t + (j : ℝ) * Real.log (p : ℝ)) -
                         prefixRetainedDensity
                            (bandStart bandLen (t + (j : ℝ) * Real.log (p : ℝ))) eta 0
                            (t + (j : ℝ) * Real.log (p : ℝ)))
              else 0
  hFourierExtract :
    (∃ C_U : ℝ, 0 ≤ C_U ∧ ∀ α : ℝ, ∀ X : ℝ, 1 ≤ X →
      (canonicalFejerRamp isRetainedPrime
        (fun p j => ∑ h ∈ supp p, (prob p h : ℂ) * Matrix.trace (U.ρ (h ^ j))) α X).re ≤
        C_U * X * Real.log (2 + |α|)) →
    canonicalPrimePowSum isRetainedPrime
      (fun p j => ∑ h ∈ supp p, (prob p h : ℂ) * Matrix.trace (U.ρ (h ^ j)))
      =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2)
  hChebyshevHigher :
    canonicalHigherPowSum isRetainedPrime
      (fun p j => ∑ h ∈ supp p, (prob p h : ℂ) * Matrix.trace (U.ρ (h ^ j)))
      =O[atTop] (fun x : ℝ => Real.sqrt x)
  logEulerLimit : ℂ → ℂ
  hPartialSummation :
    canonicalPrimeLogSum isRetainedPrime
      (fun p j => ∑ h ∈ supp p, (prob p h : ℂ) * Matrix.trace (U.ρ (h ^ j)))
      =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) →
    canonicalPrimeSum isRetainedPrime
      (fun p j => ∑ h ∈ supp p, (prob p h : ℂ) * Matrix.trace (U.ρ (h ^ j)))
      =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) ∧
    (∀ K : Set ℂ, K ⊆ HalfPlaneGt ((1 : ℝ) / 2) → IsCompact K →
      TendstoUniformlyOn
        (canonicalLogEulerPartial isRetainedPrime
          (fun p j => ∑ h ∈ supp p, (prob p h : ℂ) * Matrix.trace (U.ρ (h ^ j))))
        logEulerLimit atTop K) ∧
    DifferentiableOn ℂ logEulerLimit (HalfPlaneGt ((1 : ℝ) / 2))

attribute [instance] ManyIntervalProfileContext.instDecRetained
attribute [instance] ManyIntervalProfileContext.instGroupH
attribute [instance] ManyIntervalProfileContext.instDistLat
attribute [instance] ManyIntervalProfileContext.instOrderBot

def ManyIntervalProfileContext.b (M : ManyIntervalProfileContext) (p j : ℕ) : ℂ :=
  ∑ h ∈ M.supp p, (M.prob p h : ℂ) * Matrix.trace (M.U.ρ (h ^ j))

noncomputable def ManyIntervalProfileContext.fejerRamp (M : ManyIntervalProfileContext)
    (α X : ℝ) : ℂ :=
  canonicalFejerRamp M.isRetainedPrime M.b α X

noncomputable def ManyIntervalProfileContext.primePowSum (M : ManyIntervalProfileContext)
    (x : ℝ) : ℂ :=
  canonicalPrimePowSum M.isRetainedPrime M.b x

noncomputable def ManyIntervalProfileContext.primeSum (M : ManyIntervalProfileContext)
    (x : ℝ) : ℂ :=
  canonicalPrimeSum M.isRetainedPrime M.b x

noncomputable def ManyIntervalProfileContext.logEulerPartial (M : ManyIntervalProfileContext)
    (N : ℕ) (s : ℂ) : ℂ :=
  canonicalLogEulerPartial M.isRetainedPrime M.b N s

/-! ### 2. Corollary 2.3: Finite-Index Induced Orbit Trace (Arbitrary Ambient Group `G`) -/

/-- Concrete Frobenius character of the induced representation `Ind_{G_D}^G W` evaluated at
`h_p ^ a` for an arbitrary (possibly infinite compact) ambient group `G` with finite-index
subgroup `GD` (`[Finite (G ⧸ GD)]`). -/
noncomputable def inducedFrobTrace {G : Type*} [Group G]
    (GD : Subgroup G) [Finite (G ⧸ GD)] [DecidablePred (· ∈ GD)] {d : ℕ}
    (W : UnitaryMatrixRep GD d) (h_p : G) (a : ℕ) : ℂ :=
  letI : Fintype (G ⧸ GD) := Fintype.ofFinite _
  ∑ y : G ⧸ GD,
    if hFix : (Quotient.out y)⁻¹ * h_p ^ a * Quotient.out y ∈ GD then
      Matrix.trace (W.ρ ⟨(Quotient.out y)⁻¹ * h_p ^ a * Quotient.out y, hFix⟩)
    else 0

/-- Orthogonal complement of `W.fixedSubspace` in `Fin d → ℂ` under the standard Hermitian
inner product `dotProduct (star u) v`. -/
def UnitaryMatrixRep.fixedOrthComplement {H : Type*} [Group H] {d : ℕ}
    (W : UnitaryMatrixRep H d) : Submodule ℂ (Fin d → ℂ) where
  carrier := {v : Fin d → ℂ | ∀ u ∈ W.fixedSubspace, dotProduct (star u) v = 0}
  add_mem' ha hb u hu := by rw [dotProduct_add, ha u hu, hb u hu, add_zero]
  zero_mem' u _ := dotProduct_zero (star u)
  smul_mem' r _ ha u hu := by rw [dotProduct_smul, ha u hu, smul_zero]

lemma UnitaryMatrixRep.fixedOrthComplement_invariant {H : Type*} [Group H] {d : ℕ}
    (W : UnitaryMatrixRep H d) (g : H) {v : Fin d → ℂ} (hv : v ∈ W.fixedOrthComplement) :
    W.ρ g *ᵥ v ∈ W.fixedOrthComplement := by
  intro u hu
  have hAdjEq : (W.ρ g)ᴴ = W.ρ g⁻¹ := by
    calc
      (W.ρ g)ᴴ = 1 * (W.ρ g)ᴴ := (Matrix.one_mul _).symm
      _ = (W.ρ g⁻¹ * W.ρ g) * (W.ρ g)ᴴ := by rw [← map_mul, inv_mul_cancel, map_one]
      _ = W.ρ g⁻¹ * (W.ρ g * (W.ρ g)ᴴ) := Matrix.mul_assoc _ _ _
      _ = W.ρ g⁻¹ * 1 := by rw [W.hUnitary g]
      _ = W.ρ g⁻¹ := Matrix.mul_one _
  have hLeft : (W.ρ g)ᴴ * W.ρ g = 1 := by
    rw [hAdjEq, ← map_mul, inv_mul_cancel, map_one]
  have huFix : W.ρ g *ᵥ u = u := hu g
  have hStep : dotProduct (star u) (W.ρ g *ᵥ v) =
      dotProduct (star (W.ρ g *ᵥ u)) (W.ρ g *ᵥ v) := by rw [huFix]
  rw [hStep]
  have hAdj : dotProduct (star (W.ρ g *ᵥ u)) (W.ρ g *ᵥ v) =
      dotProduct (star u) (((W.ρ g)ᴴ * W.ρ g) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    calc
      ∑ x : Fin d, ∑ j : Fin d, ∑ i : Fin d,
          star (W.ρ g x i) * star (u i) * (W.ρ g x j * v j)
          = ∑ x : Fin d, ∑ i : Fin d, ∑ j : Fin d,
              star (W.ρ g x i) * star (u i) * (W.ρ g x j * v j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin d, ∑ x : Fin d, ∑ j : Fin d,
              star (W.ρ g x i) * star (u i) * (W.ρ g x j * v j) := Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin d, ∑ x : Fin d,
              star (u i) * (star (W.ρ g x i) * W.ρ g x j * v j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
  rw [hAdj, hLeft, Matrix.one_mulVec]
  exact hv u hu

/-- Restricted action of `W.ρ g` on `W.fixedOrthComplement`. -/
def UnitaryMatrixRep.fixedOrthMap {H : Type*} [Group H] {d : ℕ}
    (W : UnitaryMatrixRep H d) (g : H) :
    W.fixedOrthComplement →ₗ[ℂ] W.fixedOrthComplement where
  toFun v := ⟨W.ρ g *ᵥ v.1, W.fixedOrthComplement_invariant g v.2⟩
  map_add' u v := Subtype.ext (by simpa using Matrix.mulVec_add (W.ρ g) u.1 v.1)
  map_smul' r v := Subtype.ext (by simpa using Matrix.mulVec_smul (W.ρ g) r v.1)

/-- Orbit decomposition of the finite coset space `G ⧸ GD` under left multiplication by `h_p`
(for an arbitrary, possibly infinite ambient group `G` with `[Finite (G ⧸ GD)]`). -/
structure CosetOrbitPartition (G : Type*) [Group G] (GD : Subgroup G)
    [Finite (G ⧸ GD)] [DecidablePred (· ∈ GD)] (h_p : G) where
  reps : Finset (G ⧸ GD)
  hCover : ∀ q : G ⧸ GD, ∃ y ∈ reps, ∃ k : ℕ, h_p ^ k • y = q
  hDisj : ∀ y₁ ∈ reps, ∀ y₂ ∈ reps, ∀ k : ℕ, h_p ^ k • y₁ = y₂ → y₁ = y₂

noncomputable def CosetOrbitPartition.resDeg {G : Type*} [Group G]
    {GD : Subgroup G} [Finite (G ⧸ GD)] [DecidablePred (· ∈ GD)] {h_p : G}
    (_ : CosetOrbitPartition G GD h_p) (y : G ⧸ GD) : ℕ :=
  Function.minimalPeriod (fun q : G ⧸ GD => h_p • q) y

lemma CosetOrbitPartition.frobReturn_mem {G : Type*} [Group G]
    {GD : Subgroup G} [Finite (G ⧸ GD)] [DecidablePred (· ∈ GD)] {h_p : G}
    (P : CosetOrbitPartition G GD h_p) (y : G ⧸ GD) :
    (Quotient.out y)⁻¹ * h_p ^ (P.resDeg y) * Quotient.out y ∈ GD := by
  have hFix : h_p ^ (P.resDeg y) • y = y := by
    have hPer : Function.IsPeriodicPt (fun q : G ⧸ GD => h_p • q) (P.resDeg y) y :=
      Function.isPeriodicPt_minimalPeriod _ y
    have hIter : ∀ n : ℕ, (fun q : G ⧸ GD => h_p • q)^[n] y = h_p ^ n • y := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
    simpa [Function.IsPeriodicPt, Function.IsFixedPt, hIter] using hPer
  have hMk : (QuotientGroup.mk (h_p ^ (P.resDeg y) * Quotient.out y) : G ⧸ GD) =
      QuotientGroup.mk (Quotient.out y) := by
    have hOut : (QuotientGroup.mk (Quotient.out y) : G ⧸ GD) = y := Quotient.out_eq y
    calc
      (QuotientGroup.mk (h_p ^ (P.resDeg y) * Quotient.out y) : G ⧸ GD)
          = h_p ^ (P.resDeg y) • (QuotientGroup.mk (Quotient.out y) : G ⧸ GD) := rfl
      _ = h_p ^ (P.resDeg y) • y := by rw [hOut]
      _ = y := hFix
      _ = QuotientGroup.mk (Quotient.out y) := hOut.symm
  have hEq := QuotientGroup.eq.mp hMk
  have hInv := GD.inv_mem hEq
  simpa [mul_assoc] using hInv

noncomputable def CosetOrbitPartition.frobReturn {G : Type*} [Group G]
    {GD : Subgroup G} [Finite (G ⧸ GD)] [DecidablePred (· ∈ GD)] {h_p : G}
    (P : CosetOrbitPartition G GD h_p) (y : G ⧸ GD) : GD :=
  ⟨(Quotient.out y)⁻¹ * h_p ^ (P.resDeg y) * Quotient.out y, P.frobReturn_mem y⟩

/-! ### 3. Lemma 3.2: `SU(2)` Elimination via Acyclic Cor. 2.3 `Sym^4` Pole Order & Paper-Direction Torus -/

/-- Closed-subgroup trichotomy for a compact subgroup `K_i ≤ SU(2)`. -/
inductive SU2SubgroupClass
  | finiteGroup
  | insideNormalizerOfTorus
  | fullSU2
  deriving DecidableEq

/-- Application context for Lemma 3.2 (strictly acyclic: uses Corollary 2.3 directly on the
measured `Sym^4` complement, NOT Theorem 3.4!):
1. Uses Corollary 2.3 (`sym4Field i : FieldPrimeContext`) on the measured `Sym^4` complement
   together with its Euler-product factorization `L_sym4 = exp(logEulerLimit) * zeta_sym4 ^ d_i`
   on `Re u > 1` (from Proposition 2.1 local polynomials) to DERIVE
   `meromorphicOrderAt (L_sym4 i) 1 = -dim (Sym^4)^{K_i}`, then combines with cuspidal
   holomorphy at `u = 1` (rank 5 vs 1) and non-finiteness to prove `cls i = .fullSU2`.
2. Proves BOTH directions of the CM subtorus annihilator equivalence `annMeasured n ↔ resT n = 0`
   in the paper's exact direction. -/
structure MonodromyImageAndTorusContext where
  r : ℕ
  c : ℕ
  K_i : Fin r → Type
  [instGroupK : ∀ i, Group (K_i i)]
  cls : Fin r → SU2SubgroupClass
  /-- Non-CM RM endomorphism / infinite monodromy excludes finite image. -/
  hInfinite : ∀ i : Fin r, cls i ≠ .finiteGroup
  /-- Linear action of `K_i` on `Sym^4(ℂ²) ≃ Fin 5 → ℂ`. -/
  sym4Act : ∀ i : Fin r, K_i i → ((Fin 5 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ))
  /-- If `K_i ⊆ N(T)`, every element acts on `Sym^4` as a diagonal or anti-diagonal element. -/
  hNormalizerModel : ∀ i : Fin r, cls i = .insideNormalizerOfTorus →
    ∀ g : K_i i, ∃ ζ : ℂ, (sym4Act i g : (Fin 5 → ℂ) → (Fin 5 → ℂ)) = sym4DiagAct ζ ∨
      (sym4Act i g : (Fin 5 → ℂ) → (Fin 5 → ℂ)) = sym4AntiDiagAct ζ
  /-- Corollary 2.3 `FieldPrimeContext` for the measured invariant-free `Sym^4` complement
  (strictly upstream of Theorem 3.4!). -/
  sym4Field : Fin r → FieldPrimeContext
  L_sym4 : Fin r → ℂ → ℂ
  zeta_sym4 : Fin r → ℂ → ℂ
  hSym4Mero : ∀ i : Fin r, MeromorphicOn (L_sym4 i) (HalfPlaneGt ((1 : ℝ) / 2))
  hSym4ZetaMero : ∀ i : Fin r, MeromorphicOn (zeta_sym4 i) (HalfPlaneGt ((1 : ℝ) / 2))
  hSym4ZetaPole : ∀ i : Fin r, meromorphicOrderAt (zeta_sym4 i) 1 = (-1 : ℤ)
  /-- Measured `Sym^4` Euler-product factorization on `Re u > 1` (from Prop. 2.1 local
  polynomials + Cor. 2.3 invariant complement): exponent is `dim (Sym^4)^{K_i}`. -/
  hSym4Euler : ∀ i : Fin r, ∀ u ∈ HalfPlaneGt 1,
    L_sym4 i u = Complex.exp ((sym4Field i).induced.logEulerLimit u) *
      (zeta_sym4 i u) ^ (Module.finrank ℂ (linearFixedSubspace (sym4Act i)))
  /-- Cuspidal holomorphy of `Sym^4` at `u = 1` (rank 5 vs 1). -/
  hSym4HoloAt1 : ∀ i : Fin r, (0 : WithTop ℤ) ≤ meromorphicOrderAt (L_sym4 i) 1
  /-- CM torus character comparison in the paper's exact direction. -/
  CharT : Type
  [instAddCommGroup : AddCommGroup CharT]
  [instTorsionFree : IsAddTorsionFree CharT]
  resT : (Fin c → ℤ) →+ CharT
  hResSurj : Function.Surjective resT
  annMeasured : (Fin c → ℤ) → Prop
  piD : ℝ → ℝ
  hPiDGrowth : Tendsto (fun x : ℝ => Real.sqrt x * Real.log (2 * x) / piD x) atTop (nhds 0)
  hPiDPos : ∀ᶠ x in atTop, (0 : ℝ) < piD x
  charSum : (Fin c → ℤ) → ℝ → ℂ
  hAlgTrivSum : ∀ n : Fin c → ℤ, resT n = 0 → ∀ᶠ x in atTop, charSum n x = (piD x : ℂ)
  hMeasuredNontrivBound : ∀ n : Fin c → ℤ, ¬ annMeasured n →
    charSum n =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x))
  hMeasuredSqToT : ∀ n : Fin c → ℤ, annMeasured n → resT (2 • n) = 0

attribute [instance] MonodromyImageAndTorusContext.instGroupK
attribute [instance] MonodromyImageAndTorusContext.instAddCommGroup
attribute [instance] MonodromyImageAndTorusContext.instTorsionFree

/-! ### 3b. Theorem 3.4: Global Unitary `H_D`-Representation from Stabilizer Pullbacks -/

/-- Global unitary `H_D`-representation construction context for Theorem 3.4:
for ONE fixed `C : PureTensorComparisonContext`, an arbitrary measurement subgroup
`H_D ≤ H`, and a surjective component-label homomorphism `label : H_D →* GD`, takes a
SINGLE global stabilizer action (`nonCMRep o`, `cmCoord o`, and `C.clifford.rho o`) on
each stabilizer pullback `H_stab o := (C.clifford.stab o).comap label` — BEFORE
quantifying over places `v` and powers `j` — and binds the local block products
`orbitMatrixProd (stepH o v)` and `orbitScalarProd (stepEH o v)` to evaluation of these
global stabilizer actions at the actual lifted coset returns
`(liftRep o y)⁻¹ * (retH v) ^ j * liftRep o y`.
From this, `theorem_3_4_global_clifford_representation_application` constructs a SINGLE
global unitary representation `P_H : UnitaryMatrixRep H_D d` (`⊕_o Ind_{H_stab o}^{H_D}
(cmMonomial_o ⊗ nonCMRep_o ⊗ rho_o)`), proves its trace at every actual return power
`(retH v) ^ j` equals `C.clifford.traceH v j = C.clifford.traceK v j = tr C.actM (frobElemM v ^ j)`,
proves `finrank P_H.fixedSubspace = C.clifford.invDimH = expectedInvDim` via `hLabelSurj`
and Frobenius reciprocity (using `hNonTrivType` on `ker label`, NOT assuming the final fixed
rank!), and proves that its orthogonal complement trace equals `C.complementField.bD v j`. -/
structure GlobalCliffordRepContext where
  C : PureTensorComparisonContext
  /-- Ambient measurement group `H` and subgroup `H_D ≤ H` (arbitrary, not assumed finite). -/
  H : Type
  [instGroupH : Group H]
  H_D : Subgroup H
  /-- Surjective finite-component label homomorphism `label : H_D →* GD`. -/
  label : H_D →* C.clifford.signTorus.GD
  hLabelSurj : Function.Surjective label
  /-- Actual marked-restriction return data: ONE prime evaluation `h_p p` per rational prime
  `p` serving all places `v` above `p = C.complementField.ratPrime v`, with residue degree
  `C.complementField.resDeg v`, `returnElem (tx v) (h_p (ratPrime v)) (resDeg v) ∈ H_D`,
  and label matching `C.clifford.frobLabel v`. -/
  tx : C.complementField.Place → H
  h_p : ℕ → H
  hRetMem : ∀ v, returnElem (tx v) (h_p (C.complementField.ratPrime v))
    (C.complementField.resDeg v) ∈ H_D
  hRetLabel : ∀ v, label ⟨returnElem (tx v) (h_p (C.complementField.ratPrime v))
    (C.complementField.resDeg v), hRetMem v⟩ = C.clifford.frobLabel v
  /-- Lifted coset representatives `liftRep o y ∈ H_D` above `Quotient.out y ∈ GD`. -/
  liftRep : ∀ o : Fin C.clifford.numOrbits,
    (C.clifford.signTorus.GD ⧸ C.clifford.stab o) → H_D
  hLiftRepLabel : ∀ o y, label (liftRep o y) = Quotient.out y
  /-- Global unitary non-CM plane representation on the stabilizer pullback
  `H_stab o := (C.clifford.stab o).comap label`. -/
  nonCMRep : ∀ o : Fin C.clifford.numOrbits,
    UnitaryMatrixRep ((C.clifford.stab o).comap label) (C.clifford.nonCMDim o)
  /-- Global 1D unitary CM coordinate characters on the stabilizer pullback `H_stab o`
  (zero-exponent coordinates `nLift o i = 0` may use dummy `1` consistently on both sides). -/
  cmCoord : ∀ (o : Fin C.clifford.numOrbits), Fin C.clifford.signTorus.c →
    ((C.clifford.stab o).comap label) →* ℂ
  hCmUnit : ∀ o i s, star (cmCoord o i s) * cmCoord o i s = 1
  /-- Trivial connected type: multiplicity-one trivial connected action on `H_stab o`. -/
  hTrivType : ∀ o, C.clifford.isTrivialBType o →
    C.clifford.nonCMDim o = 1 ∧
    (∀ s : (C.clifford.stab o).comap label, (nonCMRep o).ρ s = 1) ∧
    (∀ s : (C.clifford.stab o).comap label,
      (∏ i : Fin C.clifford.signTorus.c, (cmCoord o i s) ^ (C.clifford.nLift o i)) = 1)
  /-- Nontrivial connected type: absence of nonzero `ker label`-fixed vectors on the connected
  action `cmMonomial_o ⊗ nonCMRep_o`. -/
  hNonTrivType : ∀ o, ¬ C.clifford.isTrivialBType o →
    ∀ v : Fin (C.clifford.nonCMDim o) → ℂ,
      (∀ s : (C.clifford.stab o).comap label, label s.1 = 1 →
        ((∏ i : Fin C.clifford.signTorus.c, (cmCoord o i s) ^ (C.clifford.nLift o i)) •
          (nonCMRep o).ρ s) *ᵥ v = v) → v = 0
  /-- Local block products `orbitMatrixProd (stepH o v)` and `orbitScalarProd (stepEH o v)`
  at every fixed coset `y` are evaluations of the single global stabilizer actions
  `nonCMRep o` and `cmCoord o` at the actual lifted coset return. -/
  hStepHBind : ∀ (o : Fin C.clifford.numOrbits) (v : C.complementField.Place) (j : ℕ)
      (_hj : 1 ≤ j) (y : C.clifford.signTorus.GD ⧸ C.clifford.stab o)
      (hFix : C.clifford.fixedCoset o v j y),
    orbitMatrixProd (C.clifford.stepH o v) (C.clifford.frobLabel v) j y =
      (nonCMRep o).ρ ⟨(liftRep o y)⁻¹ *
          (⟨returnElem (tx v) (h_p (C.complementField.ratPrime v))
            (C.complementField.resDeg v), hRetMem v⟩ : H_D) ^ j * liftRep o y, by
        show label _ ∈ C.clifford.stab o
        simpa only [CliffordOrbitContext.fixedCoset, CliffordOrbitContext.cosetReturn,
          map_mul, map_inv, map_pow, hLiftRepLabel, hRetLabel] using hFix⟩
  hStepEHBind : ∀ (o : Fin C.clifford.numOrbits) (v : C.complementField.Place) (j : ℕ)
      (_hj : 1 ≤ j) (y : C.clifford.signTorus.GD ⧸ C.clifford.stab o)
      (hFix : C.clifford.fixedCoset o v j y) (i : Fin C.clifford.signTorus.c),
    orbitScalarProd (fun z => C.clifford.stepEH o v z i) (C.clifford.frobLabel v) j y =
      cmCoord o i ⟨(liftRep o y)⁻¹ *
          (⟨returnElem (tx v) (h_p (C.complementField.ratPrime v))
            (C.complementField.resDeg v), hRetMem v⟩ : H_D) ^ j * liftRep o y, by
        show label _ ∈ C.clifford.stab o
        simpa only [CliffordOrbitContext.fixedCoset, CliffordOrbitContext.cosetReturn,
          map_mul, map_inv, map_pow, hLiftRepLabel, hRetLabel] using hFix⟩

attribute [instance] GlobalCliffordRepContext.instGroupH

/-- Actual return element `returnElem (G.tx v) (G.h_p (ratPrime v)) (resDeg v)` in `G.H_D`. -/
def GlobalCliffordRepContext.retH (G : GlobalCliffordRepContext)
    (v : G.C.complementField.Place) : G.H_D :=
  ⟨returnElem (G.tx v) (G.h_p (G.C.complementField.ratPrime v))
    (G.C.complementField.resDeg v), G.hRetMem v⟩

lemma GlobalCliffordRepContext.retHConj_mem (G : GlobalCliffordRepContext)
    (v : G.C.complementField.Place) (h₀ : G.H_D) :
    returnElem (G.tx v * h₀.1) (G.h_p (G.C.complementField.ratPrime v))
      (G.C.complementField.resDeg v) ∈ G.H_D := by
  have hEq : returnElem (G.tx v * h₀.1) (G.h_p (G.C.complementField.ratPrime v))
        (G.C.complementField.resDeg v) =
      h₀.1⁻¹ * returnElem (G.tx v) (G.h_p (G.C.complementField.ratPrime v))
        (G.C.complementField.resDeg v) * h₀.1 := by
    simp only [returnElem, mul_inv_rev, mul_assoc]
  rw [hEq]
  exact G.H_D.mul_mem (G.H_D.mul_mem (G.H_D.inv_mem h₀.2) (G.hRetMem v)) h₀.2

/-- Conjugated return element `returnElem (G.tx v * h₀) (G.h_p (ratPrime v)) (resDeg v)` in `G.H_D`. -/
def GlobalCliffordRepContext.retHConj (G : GlobalCliffordRepContext)
    (v : G.C.complementField.Place) (h₀ : G.H_D) : G.H_D :=
  ⟨returnElem (G.tx v * h₀.1) (G.h_p (G.C.complementField.ratPrime v))
    (G.C.complementField.resDeg v), G.retHConj_mem v h₀⟩

/-! ### 4. Theorem 3.5: All-Rep Joint Sato--Tate Derived Directly from Thm. 3.4 Instances -/

/-- All-representation Joint Sato--Tate context on ONE fixed compact group `K`, finite discrete
Galois quotient `Q`, left-invariant Haar expectation `haarK`, and ONE fixed sample sequence
`samples x`:
- `hExactDecomp` (Peter--Weyl complete reducibility) expresses EVERY finite-dimensional
  continuous unitary representation character as an exact finite `ℕ`-linear combination of
  `irredChar`.
- Takes actual `PureTensorComparisonContext` instances (`repComp j i`, `trivComp i`) so the
  pointwise complement-trace subtraction `bD = χ_i(projQ(frob)) * irredChar j (frob) - invDim`
  AND the `JointSatoTateContext` sum identities `hAllCharSum` / `hTrivFieldSum` are ALL
  DERIVED inside the proof via `clifford_orbit_power_trace_match` + `hComplementTrace`! -/
structure AllRepJointSatoTateContext where
  scope : MarkedFamilyScope
  K : Type
  [instGroupK : Group K]
  [instTopK : TopologicalSpace K]
  [instCompactK : CompactSpace K]
  [instTopGroupK : IsTopologicalGroup K]
  Q : Type
  [instGroupQ : Group Q]
  [instFintypeQ : Fintype Q]
  [instDecEqQ : DecidableEq Q]
  [instTopQ : TopologicalSpace Q]
  [instDiscQ : DiscreteTopology Q]
  projQ : K →* Q
  hProjCont : Continuous projQ
  hProjSurj : Function.Surjective projQ
  C : Finset Q
  hConjInv : ∀ g x : Q, x ∈ C → g * x * g⁻¹ ∈ C
  numChars : ℕ
  coeff : Fin numChars → ℂ
  χ : Fin numChars → Q → ℂ
  hIndicatorExpand : ∀ g : Q,
    (if g ∈ C then (1 : ℂ) else 0) = ∑ i : Fin numChars, coeff i * χ i g
  haarK : C(K, ℂ) →ₗ[ℂ] ℂ
  hHaarOne : haarK 1 = 1
  hHaarLeftInv : ∀ (g : K) (f : C(K, ℂ)),
    haarK ⟨fun k => f (g * k), f.continuous.comp (continuous_const.mul continuous_id)⟩ = haarK f
  hHaarAbs : ∀ f : C(K, ℂ),
    ‖haarK f‖ ≤
      (haarK ⟨fun k => (‖f k‖ : ℂ), Complex.continuous_ofReal.comp f.continuous.norm⟩).re
  hHaarMono : ∀ f g : C(K, ℂ), (∀ k : K, (f k).re ≤ (g k).re) → (haarK f).re ≤ (haarK g).re
  Sample : Type
  [instDecEqSample : DecidableEq Sample]
  samples : ℝ → Finset Sample
  frobK : Sample → K
  IrredIdx : Type
  irredChar : IrredIdx → C(K, ℂ)
  hIrredClass : ∀ j : IrredIdx, IsClassFunction (irredChar j)
  hExactDecomp : ∀ (d : ℕ) (U : UnitaryMatrixRep K d),
    Continuous (fun k : K => Matrix.trace (U.ρ k)) →
    ∃ (s : Finset IrredIdx) (mult : IrredIdx → ℕ),
      ∀ k : K, Matrix.trace (U.ρ k) = ∑ j ∈ s, (mult j : ℂ) * irredChar j k
  hIrredDense : ∀ (f : C(K, ℂ)), IsClassFunction f → ∀ (ε : ℝ), 0 < ε →
    ∃ (s : Finset IrredIdx) (c : IrredIdx → ℂ),
      ∀ k : K, ‖f k - ∑ j ∈ s, c j * irredChar j k‖ ≤ ε
  /-- Actual Theorem 3.4 `PureTensorComparisonContext` for each product character
  `(χ_i ∘ projQ) ⊗ irredChar j` and for each quotient character `χ_i ∘ projQ`. -/
  repComp : IrredIdx → Fin numChars → PureTensorComparisonContext
  placeOf : ∀ (j : IrredIdx) (i : Fin numChars), Sample → (repComp j i).complementField.Place
  /-- Frobenius `K`-trace of the product character equals `clifford.traceK` at `j = 1`. -/
  hRepTraceK : ∀ (j : IrredIdx) (i : Fin numChars) (v : Sample),
    (repComp j i).clifford.traceK (placeOf j i v) 1 =
      χ i (projQ (frobK v)) * irredChar j (frobK v)
  /-- Haar mean equals `K`-invariant dimension `clifford.invDimK`. -/
  hRepHaarEqInv : ∀ (j : IrredIdx) (i : Fin numChars),
    haarK (⟨fun k => χ i (projQ k),
      (continuous_of_discreteTopology (f := χ i)).comp hProjCont⟩ * irredChar j) =
      ((repComp j i).clifford.invDimK : ℂ)
  hRepSameSampleSum : ∀ (j : IrredIdx) (i : Fin numChars) (x : ℝ),
    (repComp j i).complementField.placePrimeSum ∅ x =
      ∑ v ∈ samples x, (repComp j i).complementField.bD (placeOf j i v) 1
  trivComp : Fin numChars → PureTensorComparisonContext
  trivPlaceOf : ∀ i : Fin numChars, Sample → (trivComp i).complementField.Place
  hTrivTraceK : ∀ (i : Fin numChars) (v : Sample),
    (trivComp i).clifford.traceK (trivPlaceOf i v) 1 = χ i (projQ (frobK v))
  hTrivHaarEqInv : ∀ i : Fin numChars,
    haarK ⟨fun k => χ i (projQ k),
      (continuous_of_discreteTopology (f := χ i)).comp hProjCont⟩ =
      ((trivComp i).clifford.invDimK : ℂ)
  hTrivSameSampleSum : ∀ (i : Fin numChars) (x : ℝ),
    (trivComp i).complementField.placePrimeSum ∅ x =
      ∑ v ∈ samples x, (trivComp i).complementField.bD (trivPlaceOf i v) 1
  hPiDGrowth :
    Tendsto (fun x : ℝ => Real.sqrt x * Real.log (2 * x) / ((samples x).card : ℝ)) atTop (nhds 0)
  hPiDPos : ∀ᶠ x in atTop, (0 : ℝ) < ((samples x).card : ℝ)

attribute [instance] AllRepJointSatoTateContext.instGroupK
attribute [instance] AllRepJointSatoTateContext.instTopK
attribute [instance] AllRepJointSatoTateContext.instCompactK
attribute [instance] AllRepJointSatoTateContext.instTopGroupK
attribute [instance] AllRepJointSatoTateContext.instGroupQ
attribute [instance] AllRepJointSatoTateContext.instFintypeQ
attribute [instance] AllRepJointSatoTateContext.instDecEqQ
attribute [instance] AllRepJointSatoTateContext.instTopQ
attribute [instance] AllRepJointSatoTateContext.instDiscQ
attribute [instance] AllRepJointSatoTateContext.instDecEqSample

def AllRepJointSatoTateContext.indicatorCont (A : AllRepJointSatoTateContext) : C(A.K, ℂ) :=
  ⟨fun k => if A.projQ k ∈ A.C then 1 else 0,
    (continuous_of_discreteTopology (f := fun q : A.Q => if q ∈ A.C then (1 : ℂ) else 0)).comp
      A.hProjCont⟩

def AllRepJointSatoTateContext.piD (A : AllRepJointSatoTateContext) (x : ℝ) : ℝ :=
  ((A.samples x).card : ℝ)

def AllRepJointSatoTateContext.piDC (A : AllRepJointSatoTateContext) (x : ℝ) : ℝ :=
  (((A.samples x).filter (fun v => A.projQ (A.frobK v) ∈ A.C)).card : ℝ)

def AllRepJointSatoTateContext.charSumC (A : AllRepJointSatoTateContext)
    (f : C(A.K, ℂ)) (x : ℝ) : ℂ :=
  ∑ v ∈ (A.samples x).filter (fun v => A.projQ (A.frobK v) ∈ A.C), f (A.frobK v)

noncomputable def AllRepJointSatoTateContext.muC (A : AllRepJointSatoTateContext) : ℝ :=
  (A.C.card : ℝ) / (Fintype.card A.Q : ℝ)

noncomputable def AllRepJointSatoTateContext.haarIntegral (A : AllRepJointSatoTateContext)
    (f : C(A.K, ℂ)) : ℂ :=
  A.haarK (A.indicatorCont * f)

/-! ### 5. Theorem 3.6: Unified Graded-Algebra Labeled-Copy Descent Context -/

/-- Graded `ℚ`-algebra cohomology model: `A` is the full ambient graded cohomology ring
`H^*(Y, ℚ)` (containing non-invariant degree-1 generators and all wedge products), while
`H d ≤ A` is the graded **potential Tate / `SL_2`-invariant subspace** in degree `d`
(so for non-CM `E²` at `j = 1`, `dim H 2 = 3` rather than `6`!), containing central
Lefschetz `(1,1)` divisor classes `deg2Lefschetz ≤ H 2`. -/
structure LabeledCopyRealizationContext where
  A : Type
  [instRingA : Ring A]
  [instAlgA : Algebra ℚ A]
  H : ℕ → Submodule ℚ A
  [instFinH : ∀ d, FiniteDimensional ℚ (H d)]
  hOne : (1 : A) ∈ H 0
  hMul : ∀ {d₁ d₂ : ℕ}, ∀ x ∈ H d₁, ∀ y ∈ H d₂, x * y ∈ H (d₁ + d₂)
  deg2Lefschetz : Submodule ℚ A
  hDeg2Sub : deg2Lefschetz ≤ H 2
  /-- Even-degree Lefschetz `(1,1)` divisor classes are central in graded-commutative cohomology. -/
  hDeg2Central : ∀ ω ∈ deg2Lefschetz, ∀ a : A, ω * a = a * ω

attribute [instance] LabeledCopyRealizationContext.instRingA
attribute [instance] LabeledCopyRealizationContext.instAlgA
attribute [instance] LabeledCopyRealizationContext.instFinH

/-- Multilinear `2q`-fold cup map sending a tensor `T ∈ (ℚ^2)^{⊗ 2q}` to the graded cup product
of labeled degree-1 `SL_2`-factor classes `gen : Fin (2 * q) → Fin 2 → A`. -/
def LabeledCopyRealizationContext.cupTensor (L : LabeledCopyRealizationContext)
    (q : ℕ) (gen : Fin (2 * q) → Fin 2 → L.A) :
    ((Fin (2 * q) → Fin 2) → ℚ) →ₗ[ℚ] L.A where
  toFun T := ∑ w : Fin (2 * q) → Fin 2, T w • (List.ofFn (fun i : Fin (2 * q) => gen i (w i))).prod
  map_add' T₁ T₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r T := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- Unified Strong Tate graded-algebra descent context: identifies the cohomology graded pieces
`H_Y d := L.H d`, cup product = ring multiplication in `L.A`, and ALL non-CM copy/factor maps
`nonCMInvMap q ι := L.cupTensor q (gen q ι)` directly on ONE unified object — **NO**
`hAltToLefschetz` premise (derived inside Lean via innermost-arc induction!). -/
structure LabeledCopyDescentContext extends LabeledCopyRealizationContext where
  j : ℕ
  G : Type
  [instGroupG : Group G]
  [instFintypeG : Fintype G]
  V_X : Type
  [instAddX : AddCommGroup V_X]
  [instModX : Module ℚ V_X]
  [instFinX : FiniteDimensional ℚ V_X]
  pull : H (2 * j) →ₗ[ℚ] V_X
  push : V_X →ₗ[ℚ] H (2 * j)
  deg : ℕ
  hDegPos : 1 ≤ deg
  hPullPush : ∀ v : V_X, pull (push v) = (deg : ℚ) • v
  act : G → (V_X →ₗ[ℚ] V_X)
  hActOne : ∀ v, act 1 v = v
  hActMul : ∀ g h v, act (g * h) v = act g (act h v)
  /-- Graded algebraic cycle subspaces `AlgY d ≤ H d` containing `1`, `deg2Lefschetz`, and
  `cmHodgeAlg d`, closed under ring multiplication `*`. -/
  AlgY : ∀ d, Submodule ℚ (H d)
  hUnitAlg : (⟨1, hOne⟩ : H 0) ∈ AlgY 0
  hAlgMul : ∀ {d₁ d₂ : ℕ}, ∀ (x : H d₁), x ∈ AlgY d₁ → ∀ (y : H d₂), y ∈ AlgY d₂ →
    (⟨x.1 * y.1, hMul x.1 x.2 y.1 y.2⟩ : H (d₁ + d₂)) ∈ AlgY (d₁ + d₂)
  hDeg2Alg : ∀ (ω : A) (hω : ω ∈ deg2Lefschetz), (⟨ω, hDeg2Sub hω⟩ : H 2) ∈ AlgY 2
  cmHodgeAlg : ∀ d, Submodule ℚ (H d)
  hCMAlg : ∀ d, cmHodgeAlg d ≤ AlgY d
  /-- Labeled degree-1 `SL_2`-factor generators in the ambient cohomology ring `A` (NOT
  required to lie in the potential-invariant subspace `H 1` — only their pairwise alternating
  2-forms land in `deg2Lefschetz ≤ H 2`!). -/
  nonCMIdx : ℕ → Type
  gen : ∀ q : ℕ, nonCMIdx q → Fin (2 * q) → Fin 2 → A
  hGenPairLef : ∀ q ι (i j : Fin (2 * q)), i < j →
    gen q ι i 0 * gen q ι j 1 - gen q ι i 1 * gen q ι j 0 ∈ deg2Lefschetz
  /-- Kunneth summands of `H (2 * j)` spanned by multi-factor products of `cupTensor` images
  of `SL_2`-invariants cupped with CM Hodge classes. -/
  kunnethTerm : Fin (2 * j + 1) → Submodule ℚ (H (2 * j))
  hKunnethSpan : (⨆ a : Fin (2 * j + 1), kunnethTerm a) = ⊤
  hCentralSL2Fix : ∀ (a : Fin (2 * j + 1)) (v : H (2 * j)), v ∈ kunnethTerm a →
    ((-1 : ℚ) ^ (a : ℕ)) • v = v
  hEvenKunnethCup : ∀ (p : ℕ) (hp : 2 * p < 2 * j + 1),
    kunnethTerm ⟨2 * p, hp⟩ ≤
      Submodule.span ℚ
        {v : H (2 * j) | ∃ (r : ℕ) (qs : Fin r → ℕ)
          (ι : ∀ i : Fin r, nonCMIdx (qs i))
          (Ts : ∀ i : Fin r, sl2TensorInvSubspace (qs i))
          (z : H (2 * (j - p))),
          gradedCupDeg (2 * (j - p)) r qs = 2 * j ∧
          z ∈ cmHodgeAlg (2 * (j - p)) ∧
          v.1 = z.1 * (List.ofFn (fun i : Fin r =>
            toLabeledCopyRealizationContext.cupTensor (qs i) (gen (qs i) (ι i)) (Ts i).1)).prod}
  hAlgStable : ∀ g : G, ∀ v ∈ (AlgY (2 * j)).map pull, act g v ∈ (AlgY (2 * j)).map pull

attribute [instance] LabeledCopyDescentContext.instGroupG
attribute [instance] LabeledCopyDescentContext.instFintypeG
attribute [instance] LabeledCopyDescentContext.instAddX
attribute [instance] LabeledCopyDescentContext.instModX
attribute [instance] LabeledCopyDescentContext.instFinX

def LabeledCopyDescentContext.tateSubspace (D : LabeledCopyDescentContext) :
    Submodule ℚ D.V_X where
  carrier := {v : D.V_X | ∀ g : D.G, D.act g v = v}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero (D.act g)
  smul_mem' r _ ha g := by rw [map_smul, ha g]

def LabeledCopyDescentContext.rationalCycleSubspace (D : LabeledCopyDescentContext) :
    Submodule ℚ D.V_X :=
  ((D.AlgY (2 * D.j)).map D.pull) ⊓ D.tateSubspace

/-! ### 6. Remark 4.2: Literal `sl₂` and `sl₂ × sl₂` Invariant Subspaces of `Sym^m ⊗ Sym^n` -/

def sl2DiagH (m n : ℕ) (T : Fin (m + 1) → Fin (n + 1) → ℂ) :
    Fin (m + 1) → Fin (n + 1) → ℂ :=
  fun k l => (((m : ℤ) + (n : ℤ) - 2 * (k.1 : ℤ) - 2 * (l.1 : ℤ) : ℤ) : ℂ) * T k l

def sl2DiagE (m n : ℕ) (T : Fin (m + 1) → Fin (n + 1) → ℂ) :
    Fin (m + 1) → Fin (n + 1) → ℂ :=
  fun k l =>
    (if hk : k.1 + 1 < m + 1 then ((k.1 + 1 : ℕ) : ℂ) * T ⟨k.1 + 1, hk⟩ l else 0) +
    (if hl : l.1 + 1 < n + 1 then ((l.1 + 1 : ℕ) : ℂ) * T k ⟨l.1 + 1, hl⟩ else 0)

def sl2DiagF (m n : ℕ) (T : Fin (m + 1) → Fin (n + 1) → ℂ) :
    Fin (m + 1) → Fin (n + 1) → ℂ :=
  fun k l =>
    (if hk : 0 < k.1 then ((m + 1 - k.1 : ℕ) : ℂ) * T ⟨k.1 - 1, by omega⟩ l else 0) +
    (if hl : 0 < l.1 then ((n + 1 - l.1 : ℕ) : ℂ) * T k ⟨l.1 - 1, by omega⟩ else 0)

def sl2DiagInvSubspace (m n : ℕ) : Submodule ℂ (Fin (m + 1) → Fin (n + 1) → ℂ) where
  carrier := {T | sl2DiagH m n T = 0 ∧ sl2DiagE m n T = 0 ∧ sl2DiagF m n T = 0}
  add_mem' := by
    rintro T₁ T₂ ⟨hH1, hE1, hF1⟩ ⟨hH2, hE2, hF2⟩
    refine ⟨?_, ?_, ?_⟩
    · funext k l
      have h1 := congrFun (congrFun hH1 k) l
      have h2 := congrFun (congrFun hH2 k) l
      simp only [sl2DiagH, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
      linear_combination h1 + h2
    · funext k l
      have h1 := congrFun (congrFun hE1 k) l
      have h2 := congrFun (congrFun hE2 k) l
      simp only [sl2DiagE, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> linear_combination h1 + h2
    · funext k l
      have h1 := congrFun (congrFun hF1 k) l
      have h2 := congrFun (congrFun hF2 k) l
      simp only [sl2DiagF, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> linear_combination h1 + h2
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩ <;> funext k l <;> simp [sl2DiagH, sl2DiagE, sl2DiagF]
  smul_mem' := by
    rintro c T ⟨hH, hE, hF⟩
    refine ⟨?_, ?_, ?_⟩
    · funext k l
      have h1 := congrFun (congrFun hH k) l
      simp only [sl2DiagH, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
      linear_combination c * h1
    · funext k l
      have h1 := congrFun (congrFun hE k) l
      simp only [sl2DiagE, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
      split_ifs at h1 ⊢ <;> linear_combination c * h1
    · funext k l
      have h1 := congrFun (congrFun hF k) l
      simp only [sl2DiagF, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
      split_ifs at h1 ⊢ <;> linear_combination c * h1

def sl2LeftH (m n : ℕ) (T : Fin (m + 1) → Fin (n + 1) → ℂ) :
    Fin (m + 1) → Fin (n + 1) → ℂ :=
  fun k l => (((m : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * T k l

def sl2LeftE (m n : ℕ) (T : Fin (m + 1) → Fin (n + 1) → ℂ) :
    Fin (m + 1) → Fin (n + 1) → ℂ :=
  fun k l => if hk : k.1 + 1 < m + 1 then ((k.1 + 1 : ℕ) : ℂ) * T ⟨k.1 + 1, hk⟩ l else 0

def sl2RightH (m n : ℕ) (T : Fin (m + 1) → Fin (n + 1) → ℂ) :
    Fin (m + 1) → Fin (n + 1) → ℂ :=
  fun k l => (((n : ℤ) - 2 * (l.1 : ℤ) : ℤ) : ℂ) * T k l

def sl2RightE (m n : ℕ) (T : Fin (m + 1) → Fin (n + 1) → ℂ) :
    Fin (m + 1) → Fin (n + 1) → ℂ :=
  fun k l => if hl : l.1 + 1 < n + 1 then ((l.1 + 1 : ℕ) : ℂ) * T k ⟨l.1 + 1, hl⟩ else 0

def sl2ProdInvSubspace (m n : ℕ) : Submodule ℂ (Fin (m + 1) → Fin (n + 1) → ℂ) where
  carrier := {T | sl2LeftH m n T = 0 ∧ sl2LeftE m n T = 0 ∧
    sl2RightH m n T = 0 ∧ sl2RightE m n T = 0}
  add_mem' := by
    rintro T₁ T₂ ⟨h1, h2, h3, h4⟩ ⟨g1, g2, g3, g4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext k l
      have a := congrFun (congrFun h1 k) l; have b := congrFun (congrFun g1 k) l
      simp only [sl2LeftH, Pi.add_apply, Pi.zero_apply] at a b ⊢; linear_combination a + b
    · funext k l
      have a := congrFun (congrFun h2 k) l; have b := congrFun (congrFun g2 k) l
      simp only [sl2LeftE, Pi.add_apply, Pi.zero_apply] at a b ⊢
      split_ifs at a b ⊢ <;> linear_combination a + b
    · funext k l
      have a := congrFun (congrFun h3 k) l; have b := congrFun (congrFun g3 k) l
      simp only [sl2RightH, Pi.add_apply, Pi.zero_apply] at a b ⊢; linear_combination a + b
    · funext k l
      have a := congrFun (congrFun h4 k) l; have b := congrFun (congrFun g4 k) l
      simp only [sl2RightE, Pi.add_apply, Pi.zero_apply] at a b ⊢
      split_ifs at a b ⊢ <;> linear_combination a + b
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext k l <;> simp [sl2LeftH, sl2LeftE, sl2RightH, sl2RightE]
  smul_mem' := by
    rintro c T ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext k l
      have a := congrFun (congrFun h1 k) l
      simp only [sl2LeftH, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at a ⊢; linear_combination c * a
    · funext k l
      have a := congrFun (congrFun h2 k) l
      simp only [sl2LeftE, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at a ⊢
      split_ifs at a ⊢ <;> linear_combination c * a
    · funext k l
      have a := congrFun (congrFun h3 k) l
      simp only [sl2RightH, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at a ⊢; linear_combination c * a
    · funext k l
      have a := congrFun (congrFun h4 k) l
      simp only [sl2RightE, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at a ⊢
      split_ifs at a ⊢ <;> linear_combination c * a

/-! ### 7. Lemma 4.3 & Theorem 4.1: Common CM Field `H' = Y · B^{nor}` & Full GRH Specialization -/

/-- Explicit common Galois CM overfield construction for Lemma 4.3:
forms `Y := normalClosure (cmLift fieldP)` and `H' := compositum Y fieldB_nor` containing
BOTH `P` and `B^{nor}`. -/
structure CommonCMFieldConstruction where
  scope : CompletedPairScope
  FieldId : Type
  subField : FieldId → FieldId → Prop
  hSubRefl : ∀ K, subField K K
  hSubTrans : ∀ {A B C}, subField A B → subField B C → subField A C
  sigOf : FieldId → FieldSignature
  isGaloisOverQ : FieldId → Prop
  fieldF : FieldId
  fieldP : FieldId
  fieldB_nor : FieldId
  hSigF : sigOf fieldF = scope.baseSignature
  hSigP : sigOf fieldP = scope.twistSignature
  hFP : subField fieldF fieldP
  hBNorTR : sigOf fieldB_nor = .totallyReal
  hBNorGalois : isGaloisOverQ fieldB_nor
  cmLift : FieldId → FieldId
  hLiftSub : ∀ K, subField K (cmLift K)
  hLiftCM : ∀ K, IsTotallyRealOrCM (sigOf K) → sigOf (cmLift K) = .cm
  normalClosure : FieldId → FieldId
  hNormSub : ∀ K, subField K (normalClosure K)
  hNormCM : ∀ K, sigOf K = .cm → sigOf (normalClosure K) = .cm
  hNormGalois : ∀ K, isGaloisOverQ (normalClosure K)
  compositum : FieldId → FieldId → FieldId
  hCompLeft : ∀ A B, subField A (compositum A B)
  hCompRight : ∀ A B, subField B (compositum A B)
  hCompCM : ∀ A B, sigOf A = .cm → sigOf B = .totallyReal → sigOf (compositum A B) = .cm
  hCompGalois : ∀ A B, isGaloisOverQ A → isGaloisOverQ B → isGaloisOverQ (compositum A B)
  p₁ : ℕ
  p₂ : ℕ
  hp₁_prime : Nat.Prime p₁
  hp₂_prime : Nat.Prime p₂
  hp_distinct : p₁ ≠ p₂
  unramifiedIn : ℕ → FieldId → Prop
  splitsInB : ℕ → Prop
  splitsInBNor : ℕ → Prop
  hUnramY₁ : unramifiedIn p₁ (normalClosure (cmLift fieldP))
  hUnramY₂ : unramifiedIn p₂ (normalClosure (cmLift fieldP))
  hSplit₁ : splitsInB p₁
  hSplit₂ : splitsInB p₂
  hSplitToNormal : ∀ p, Nat.Prime p → splitsInB p → splitsInBNor p
  hUnramUpstairs : ∀ p, unramifiedIn p (normalClosure (cmLift fieldP)) → splitsInBNor p →
    unramifiedIn p (compositum (normalClosure (cmLift fieldP)) fieldB_nor)
  solvableDepth : FieldId → ℕ
  isSolvableBelow : FieldId → Prop
  hH'Solvable : isSolvableBelow (compositum (normalClosure (cmLift fieldP)) fieldB_nor)
  hasCuspidalRealization : FieldId → Prop
  hTopAutomorphy :
    sigOf (compositum (normalClosure (cmLift fieldP)) fieldB_nor) = .cm →
    Nat.Prime p₁ → Nat.Prime p₂ → p₁ ≠ p₂ →
    unramifiedIn p₁ (compositum (normalClosure (cmLift fieldP)) fieldB_nor) →
    unramifiedIn p₂ (compositum (normalClosure (cmLift fieldP)) fieldB_nor) →
    splitsInBNor p₁ → splitsInBNor p₂ →
    hasCuspidalRealization (compositum (normalClosure (cmLift fieldP)) fieldB_nor)
  chainAt : ∀ K, subField fieldF K →
    subField K (compositum (normalClosure (cmLift fieldP)) fieldB_nor) →
    isSolvableBelow K → (Fin (solvableDepth K + 1) → FieldId)
  hChainStart : ∀ K hFK hKH hSolv,
    chainAt K hFK hKH hSolv ⟨0, Nat.zero_lt_succ _⟩ =
      compositum (normalClosure (cmLift fieldP)) fieldB_nor
  hChainEnd : ∀ K hFK hKH hSolv,
    chainAt K hFK hKH hSolv ⟨solvableDepth K, Nat.lt_succ_self _⟩ = K
  hCyclicStep : ∀ K hFK hKH hSolv (idx : ℕ) (hIdx : idx < solvableDepth K),
    hasCuspidalRealization (chainAt K hFK hKH hSolv ⟨idx, Nat.lt_succ_of_lt hIdx⟩) →
    hasCuspidalRealization (chainAt K hFK hKH hSolv ⟨idx + 1, Nat.succ_lt_succ hIdx⟩)

def CommonCMFieldConstruction.toSimultaneousAutomorphyContext
    (C : CommonCMFieldConstruction) : SimultaneousAutomorphyContext where
  scope := C.scope
  FieldId := C.FieldId
  subField := C.subField
  hSubRefl := C.hSubRefl
  hSubTrans := C.hSubTrans
  sigOf := C.sigOf
  isGaloisOverQ := C.isGaloisOverQ
  fieldF := C.fieldF
  fieldP := C.fieldP
  fieldY := C.normalClosure (C.cmLift C.fieldP)
  fieldH' := C.compositum (C.normalClosure (C.cmLift C.fieldP)) C.fieldB_nor
  hSigF := C.hSigF
  hSigP := C.hSigP
  hFP := C.hFP
  hPY := C.hSubTrans (C.hLiftSub C.fieldP) (C.hNormSub (C.cmLift C.fieldP))
  hYH' := C.hCompLeft (C.normalClosure (C.cmLift C.fieldP)) C.fieldB_nor
  hYCM := C.hNormCM (C.cmLift C.fieldP) (C.hLiftCM C.fieldP (C.hSigP.symm ▸ C.scope.hTwist))
  hH'CM := C.hCompCM (C.normalClosure (C.cmLift C.fieldP)) C.fieldB_nor
    (C.hNormCM (C.cmLift C.fieldP) (C.hLiftCM C.fieldP (C.hSigP.symm ▸ C.scope.hTwist)))
    C.hBNorTR
  hH'Galois := C.hCompGalois (C.normalClosure (C.cmLift C.fieldP)) C.fieldB_nor
    (C.hNormGalois (C.cmLift C.fieldP)) C.hBNorGalois
  p₁ := C.p₁
  p₂ := C.p₂
  hp₁_prime := C.hp₁_prime
  hp₂_prime := C.hp₂_prime
  hp_distinct := C.hp_distinct
  unramifiedIn := C.unramifiedIn
  splitsInB := C.splitsInB
  splitsInBNor := C.splitsInBNor
  hUnramY₁ := C.hUnramY₁
  hUnramY₂ := C.hUnramY₂
  hSplit₁ := C.hSplit₁
  hSplit₂ := C.hSplit₂
  hSplitToNormal := C.hSplitToNormal
  hUnramUpstairs := C.hUnramUpstairs
  solvableDepth := C.solvableDepth
  isSolvableBelow := C.isSolvableBelow
  hH'Solvable := C.hH'Solvable
  hasCuspidalRealization := C.hasCuspidalRealization
  hTopAutomorphy := C.hTopAutomorphy
  chainAt := C.chainAt
  hChainStart := C.hChainStart
  hChainEnd := C.hChainEnd
  hCyclicStep := C.hCyclicStep

/-- Unified Section 4 transfer & full GRH specialization context:
- Bound directly to `cmField : CommonCMFieldConstruction` (`H' = Y · B^{nor}`).
- Takes NO `hCor23RampBound`, NO `hEulerLocalRatio`, and NO `hEulerLocalRatioDual` inputs!
  - The Corollary 2.3 Fejér ramp bound is derived directly from `comp.complementField`!
  - Both `q = q_loc * (R_S / Γ_F)^e` and `q_dual = q_loc_dual * (R_S / Γ_F)^e` (and
    `hEulerLocalRatio`, `hEulerLocalRatioDual`) are derived from `R_S` and `q_loc`/`q_loc_dual`!
- Specializes the FULL 12-conjunct `theorem_4_1_completed_grh` directly onto `B`
  with all `D = F` and factor bindings enforced. -/
structure BrauerComplementTransferContext where
  cmField : CommonCMFieldConstruction
  rep : PairRepresentationData
  hRepScope : cmField.scope = rep.scope
  brauer : BrauerProductData rep cmField.toSimultaneousAutomorphyContext
  comp : PureTensorComparisonContext
  comp_dual : PureTensorComparisonContext
  hCompBaseField : comp.scope.baseFieldId = rep.scope.baseFieldId
  hCompObsEqBaseField : comp.scope.extFieldId = rep.scope.baseFieldId
  hCompDualBaseField : comp_dual.scope.baseFieldId = rep.scope.baseFieldId
  hCompDualObsEqBaseField : comp_dual.scope.extFieldId = rep.scope.baseFieldId
  hCompBase : comp.scope.baseSignature = rep.scope.baseSignature
  hCompObsEqBase : comp.scope.extSignature = rep.scope.baseSignature
  hCompDualBase : comp_dual.scope.baseSignature = rep.scope.baseSignature
  hCompDualObsEqBase : comp_dual.scope.extSignature = rep.scope.baseSignature
  hCompWeight : comp.parity.w = (rep.scope.weight : ℤ)
  hCompDualWeight : comp_dual.parity.w = (rep.scope.weight : ℤ)
  hCompFactor₁ : ∀ A₁, rep.scope.factor₁ = some A₁ → A₁ ∈ comp.scope.factors
  hCompFactor₂ : ∀ A₂, rep.scope.factor₂ = some A₂ → A₂ ∈ comp.scope.factors
  hCompDualFactor₁ : ∀ A₁, rep.scope.factor₁ = some A₁ → A₁ ∈ comp_dual.scope.factors
  hCompDualFactor₂ : ∀ A₂, rep.scope.factor₂ = some A₂ → A₂ ∈ comp_dual.scope.factors
  hCompInv : comp.clifford.invDimK = rep.invariantDim
  hCompDualInv : comp_dual.clifford.invDimK = rep.invariantDim
  Λ_F : ℂ → ℂ
  ζ_F : ℂ → ℂ
  Γ_F : ℂ → ℂ
  ε_F : ℂ → ℂ
  hΛ_F_mero : MeromorphicOn Λ_F Set.univ
  hζ_F_mero : MeromorphicOn ζ_F Set.univ
  hΓ_F_unit : HolomorphicUnitOn Γ_F (HalfPlaneGt 0)
  hΛ_F_eq_Γζ : ∀ u ∈ HalfPlaneGt 0, Λ_F u = Γ_F u * ζ_F u
  hε_F_unit : HolomorphicUnitOn ε_F Set.univ
  hZetaFuncEq : ∀ u : ℂ, Λ_F u = ε_F u * Λ_F (1 - u)
  hZetaOrdPole1 : meromorphicOrderAt ζ_F 1 = (-1 : ℤ)
  hZetaNoOtherPolesRight : ∀ u : ℂ, (1 : ℝ) / 2 ≤ u.re → u ≠ 1 →
    (0 : WithTop ℤ) ≤ meromorphicOrderAt Λ_F u
  hZetaRightUnit : ∀ u : ℂ, 1 < u.re → meromorphicOrderAt Λ_F u = (0 : ℤ)
  hZetaOrdAnalyticBoundary : ∀ t : ℝ, t ≠ 0 → AnalyticAt ℂ ζ_F (1 + (t : ℂ) * Complex.I)
  hZetaOrdTrigIneq : ∀ t : ℝ, t ≠ 0 →
    ∀ᶠ σ : ℝ in nhdsWithin 1 (Set.Ioi 1),
      (1 : ℝ) ≤ ‖ζ_F (σ : ℂ)‖ ^ 3 * ‖ζ_F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
        ‖ζ_F ((σ : ℂ) + (2 * t : ℂ) * Complex.I)‖
  hZetaOpenStripGRH : ∀ u : ℂ, 0 < u.re → u.re < 1 →
    (0 : WithTop ℤ) < meromorphicOrderAt Λ_F u → u.re = (1 : ℝ) / 2
  hZetaNotIdentZero : ∀ u : ℂ, meromorphicOrderAt Λ_F u ≠ ⊤
  /-- Finite Euler-factor product `R_S(u) = ∏_{v ∈ S} (1 - q_v^{-u})` over omitted places `S`. -/
  R_S : ℂ → ℂ
  hRS_unit : HolomorphicUnitOn R_S (HalfPlaneGt 0)
  hCompZetaEq : ∀ u ∈ HalfPlaneGt 1, comp.zeta_incomplete u = R_S u * ζ_F u
  hCompDualZetaEq : ∀ u ∈ HalfPlaneGt 1, comp_dual.zeta_incomplete u = R_S u * ζ_F u
  hZetaRightNe : ∀ u ∈ HalfPlaneGt 1, ζ_F u ≠ 0
  /-- Local bad-place and archimedean factor ratios on `Re u > 0`. -/
  q_loc : ℂ → ℂ
  q_loc_dual : ℂ → ℂ
  hq_loc_unit : HolomorphicUnitOn q_loc (HalfPlaneGt 0)
  hq_loc_dual_unit : HolomorphicUnitOn q_loc_dual (HalfPlaneGt 0)
  hLocalEulerMatch : ∀ u ∈ HalfPlaneGt 1,
    brauer.Λ u = q_loc u * comp.L_incomplete (u + (rep.scope.weight : ℂ) / 2)
  hLocalEulerMatchDual : ∀ u ∈ HalfPlaneGt 1,
    brauer.Λ_dual u = q_loc_dual u * comp_dual.L_incomplete (u + (rep.scope.weight : ℂ) / 2)
  hFejerSmallX : ∀ α : ℝ, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ X : ℝ, 0 ≤ X → X < 1 →
    (comp.complementField.placeFejerRamp ∅ α X).re ≤ C₀ * X
  hFejerInt : ∀ α : ℝ, ∀ z : ℝ, 0 < z →
    IntegrableOn (fun X : ℝ => Real.exp (-z * X) *
      (comp.complementField.placeFejerRamp ∅ α X).re) (Set.Ioi (0 : ℝ))
  /-- Holomorphic continuation of the Laplace transform on `Re w > 0` (justified by the
  fourth-degree absolute polynomial growth `O(X^4)` of the Fejér ramp via partial summation
  from the unsmoothed prime-power estimate of Corollary 2.3 at empty deletion; the linear
  Fejér ramp bound alone is one-sided on the real part), agreeing with the real-part Laplace
  integral on real `z > 0` and matching `-Re(B'/B)(1/2 + z + α i)` ONLY in the domain of
  absolute convergence `z > 1 / 2` (analytic continuation to ALL `z > 0` is PROVED in Lean!). -/
  laplaceHol : ℝ → ℂ → ℂ
  hLaplaceHolDiff : ∀ α : ℝ, DifferentiableOn ℂ (laplaceHol α) (HalfPlaneGt 0)
  hLaplaceHolReal : ∀ (α z : ℝ), 0 < z →
    laplaceHol α (z : ℂ) =
      ((z ^ 2 * ∫ X in Set.Ioi (0 : ℝ),
        Real.exp (-z * X) * (comp.complementField.placeFejerRamp ∅ α X).re : ℝ) : ℂ)
  hFejerLaplaceRight : ∀ (α z : ℝ), (1 : ℝ) / 2 < z →
    (-(deriv comp.normalizedUnit ((1 : ℂ) / 2 + (z : ℂ) + (α : ℂ) * Complex.I) /
      comp.normalizedUnit ((1 : ℂ) / 2 + (z : ℂ) + (α : ℂ) * Complex.I))).re =
    z ^ 2 * ∫ X in Set.Ioi (0 : ℝ),
      Real.exp (-z * X) * (comp.complementField.placeFejerRamp ∅ α X).re

/-- Raw invariant quotient `brauer.Λ / Λ_F^e` and its global meromorphic normal form on `B`. -/
noncomputable def BrauerComplementTransferContext.rawQuotient
    (B : BrauerComplementTransferContext) (u : ℂ) : ℂ :=
  B.brauer.Λ u / (B.Λ_F u) ^ B.rep.invariantDim

noncomputable def BrauerComplementTransferContext.continuedQuotient
    (B : BrauerComplementTransferContext) : ℂ → ℂ :=
  toMeromorphicNFOn B.rawQuotient Set.univ

end RMSatoTate.Defs
