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

1. **Section 2.2 (`ExpectationSpace`, `ManyIntervalProfileContext`):** Indexed-band expected-cost
   multi-interval deduction across `⌊X / bandLen⌋₊ + 1` band indices (`bandLen < log 2`) over a
   positive normalized linear expectation space: combines unconditional band mass/moment
   nonnegativity with supplied `1 ≤ X` per-outcome area bounds, submodular lattice splitting on
   pairwise-bottom-meet `cutSlot` families, `1 ≤ X` per-band expected cost bounds and exponential
   envelopes, `1 ≤ X` distinct-band mass–moment expectation factorization (`hBandIndep`) with
   same-band `O(X)` covariance, `1 ≤ X` baseline functions/mean identities, zero linear term, and
   summed expansion (prefix draws, actual interval cuts, and full independence are external
   realizations), using the complex entry-sum trace identity to obtain the summed quadratic term
   `(eta / 2)^2 * (M.fejerRamp α X).re` and derive the five Theorem 2.2 conclusions.
2. **Corollary 2.3 (`inducedFrobTrace`, `CosetOrbitPartition`, `fixedOrthComplement`):**
   Works for an arbitrary (possibly infinite compact) ambient group `G` with `[Finite (G ⧸ GD)]`.
3. **Lemma 3.2 (`MonodromyImageAndTorusContext`):** Acyclic (upstream of Theorem 3.4): takes
   `hInfinite` excluding `.finiteGroup` as input, combines the exponential unit from the induced
   prime estimates with separately supplied meromorphy, Euler, simple zeta pole and
   nonnegative-order laws plus `hNormalizerModel` on the `.insideNormalizerOfTorus` branch to
   force `cls i = .fullSU2`, and proves `annMeasured n ↔ resT n = 0` (subgroup, `Sym^4`, and
   cuspidality interpretations are external).
4. **Theorem 3.5 (`AllRepJointSatoTateContext`):** Uses supplied exact finite `ℕ`-linear
   decomposition (`hExactDecomp`) for EVERY finite-dimensional unitary representation `U` with
   continuous trace and uniform density of the complex linear span of `irredChar` (not requiring
   `irredChar` or `χ` to be irreducible or genuine characters), and DERIVES the pointwise
   complement identities AND `hAllCharSum` / `hTrivFieldSum` from `PureTensorComparisonContext`
   instances (`repComp j i`, `trivComp i`) via Clifford trace and rank identities plus
   `hComplementTrace`.
5. **Theorem 3.6 (`LabeledCopyDescentContext`):** Unifies an abstract associative `ℚ`-algebra `A`
   (finite-dimensional submodules `H d ≤ A` closed under multiplication, `1 ∈ H 0`, central
   `deg2Lefschetz ≤ H 2`; ambient grading and cohomology interpretations are external) with
   descent data on ONE object: derives the alternating-product conclusion via innermost-arc
   induction on `cupTensor`, proves `AlgY (2 * j) = ⊤` and `rationalCycleSubspace = tateSubspace`,
   and proves `finrank_K (rationalCycleSubspace ⊗_ℚ K) = finrank_ℚ tateSubspace`.
6. **Remark 4.2 (`sl2DiagInvSubspace`, `sl2ProdInvSubspace`):** Derives `connectedPairingDim`
   directly from the Lie algebra `sl₂` and `sl₂ × sl₂` actions on `Sym^m(ℂ²) ⊗ Sym^n(ℂ²)`.
7. **Lemma 4.3 & Theorem 4.1 (`CommonCMFieldConstruction`, `BrauerComplementTransferContext`):**
   Takes supplied abstract overfield identifiers/operations (`cmLift`, `normalClosure`,
   `compositum`) and equations for `Y` and `H' = compositum Y fieldB_nor` containing both `P` and
   `B^{nor}`, binds `brauer` to that same construction, combines the supplied holomorphic units
   `R_S`, `Γ_F`, `q_loc`, and `q_loc_dual` into the original and dual ratios
   `q = q_loc * (R_S / Γ_F)^e` and `q_dual = q_loc_dual * (R_S / Γ_F)^e` (with their
   omitted-place, bad-place, and archimedean factor interpretations external to the record),
   derives the Fejér ramp bound directly from Corollary 2.3 (NO `hCor23RampBound` premise!),
   proves the general termwise Fejér--Laplace transform for arbitrary coefficients, and
   specializes the FULL 12-conjunct `theorem_4_1_completed_grh` directly onto this unified context.
-/

@[expose] public section

open scoped BigOperators Topology Matrix
open Filter MeasureTheory Set

namespace RMSatoTate.Defs

/-! ### 1. Section 2.2: Indexed-Band Expected-Cost Profile Application -/

/-- Oscillating real or imaginary matrix-entry signal `Re(e^{-i α t} U(g)_{r, s})`
(`isIm = false`) or `Im(e^{-i α t} U(g)_{r, s})` (`isIm = true`). -/
noncomputable def entrySignal {H : Type*} [Group H] {d : ℕ} (U : UnitaryMatrixRep H d)
    (r s : Fin d) (isIm : Bool) (α t : ℝ) (g : H) : ℝ :=
  let z : ℂ := Complex.exp (-((α : ℂ) * Complex.I) * (t : ℂ)) * U.ρ g r s
  if isIm then z.im else z.re

/-- Band-index floor expression `(⌊t / bandLen⌋₊ : ℝ) * bandLen` (the left endpoint of the band
of length `bandLen` containing `t` when `0 < bandLen` and `0 ≤ t`). -/
noncomputable def bandStart (bandLen t : ℝ) : ℝ :=
  (⌊t / bandLen⌋₊ : ℝ) * bandLen

/-- Explicit scalar density formula `(4 * exp (-T / 2)) * (exp (-(t - T) / 2) / 2) * (1 / 2 + (η / 4) * a)`,
simplifying algebraically to `exp (-t / 2) * (1 + (η / 2) * a)` (interpretation via affine-mixture
mean and independent random-prefix survival probability is external). -/
noncomputable def prefixRetainedDensity (T η a t : ℝ) : ℝ :=
  (4 * Real.exp (-T / 2)) * (Real.exp (-(t - T) / 2) / 2) * (1 / 2 + (η / 4) * a)

/-- Positive normalized linear expectation on a predicate `isInt` of real functions on an
arbitrary type `Ω` (abstracting both finite laws and continuous probability spaces). -/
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

/-- Indexed-band expected-cost multi-interval deduction context (Section 2.2):
- Uses `⌊X / bandLen⌋₊ + 1` band indices (`0 < bandLen < log 2`).
- Takes a positive normalized linear `ExpectationSpace` `probSpace α X`, supplied indexed lattice
  elements `bandProfile` / pairwise-bottom-meet `cutSlot` (interval cuts and prefix draws are
  external realizations), and — for `1 ≤ X` — per-band expected cost bounds, exponential
  envelopes, supplied `hBandIndep` factoring one mass–moment expectation across distinct bands,
  supplied baseline functions/mean equations/scalar estimate, supplied per-outcome area
  inequality, zero linear term, and supplied summed expansion.
- Combines submodular splitting, `O(X)` same-band covariance, the complex unitary entry-sum
  identity `∑ r s, star (U.ρ g r s) * U.ρ (g * h) r s = tr (U.ρ h)`, and the paired `2 d²`
  real/imaginary summed quadratic term `(eta / 2)^2 * (M.fejerRamp α X).re` to derive all five
  conclusions of Theorem 2.2. -/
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
  /-- Positive amplitude parameter `η > 0`; the summed quadratic identity carries factor
  `(η / 2)^2` (motivated by local affine-test amplitude and prefix retention). -/
  eta : ℝ
  hEtaPos : 0 < eta
  /-- Positive band-length parameter `0 < bandLen < log 2` indexing `⌊X / bandLen⌋₊ + 1`
  bands and `bandStart`. -/
  bandLen : ℝ
  hBandLenPos : 0 < bandLen
  hBandLenLtLog2 : bandLen < Real.log 2
  /-- Supplied positive normalized linear `ExpectationSpace` `probSpace α X` indexed by `(α, X)`. -/
  probSpace : ℝ → ℝ → ExpectationSpace
  /-- Distributive lattice `Profile` with supplied `SubmodularCost` `submod`. -/
  Profile : Type
  [instDistLat : DistribLattice Profile]
  [instOrderBot : OrderBot Profile]
  submod : SubmodularCost Profile
  /-- Supplied lattice element `bandProfile α X r s σ k ω` for each `(r, s, σ)` (`false` = Re,
  `true` = Im), band index `k : Fin (⌊X / bandLen⌋₊ + 1)`, and `ω : (probSpace α X).Ω`. -/
  bandProfile : ∀ α X, Fin d → Fin d → Bool → Fin (⌊X / bandLen⌋₊ + 1) →
    (probSpace α X).Ω → Profile
  /-- Outcome-dependent finite family of lattice elements `cutSlot` with pairwise bottom meets
  (`hCutSlotDisj`; intended realization as subinterval phase, prefix, and cutoff refinements is
  external to this record). -/
  numCuts : ∀ α X, Fin d → Fin d → Bool → Fin (⌊X / bandLen⌋₊ + 1) → (probSpace α X).Ω → ℕ
  cutSlot : ∀ α X r s σ (k : Fin (⌊X / bandLen⌋₊ + 1)) (ω : (probSpace α X).Ω),
    Fin (numCuts α X r s σ k ω) → Profile
  hCutSlotDisj : ∀ α X r s σ k ω,
    Pairwise (fun i j => cutSlot α X r s σ k ω i ⊓ cutSlot α X r s σ k ω j = ⊥)
  /-- Per-band EXPECTED base-profile cost bound for `1 ≤ X` (expected over `probSpace α X`, not
  uniform per outcome). -/
  C_base : ℝ
  hBaseNonneg : 0 ≤ C_base
  hIntBandBaseCost : ∀ α X r s σ (k : Fin (⌊X / bandLen⌋₊ + 1)), 1 ≤ X →
    (probSpace α X).isInt (fun ω => submod.cost (bandProfile α X r s σ k ω))
  hBandBaseExpCost : ∀ α X r s σ (k : Fin (⌊X / bandLen⌋₊ + 1)), 1 ≤ X →
    (probSpace α X).expect (fun ω => submod.cost (bandProfile α X r s σ k ω)) ≤ C_base
  /-- Supplied constant `C_slot ≥ 0` bounding, for `1 ≤ X`, the per-band expected sum of
  `submod.cost (cutSlot ... j)` by `C_slot * log (2 + |α|)`, with integrability hypotheses for `1 ≤ X`. -/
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
  /-- Per-band nonnegative supplied functions `bandMass` and `bandMoment` (nonnegative for all
  `X`; integrability and exponential envelopes `C_m e^{-T_k/2}` and `C_M e^{T_k/2}` hold for
  `1 ≤ X`). -/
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
  /-- For `1 ≤ X`, supplied mass–moment expectation factorization across distinct band indices
  `k₁ ≠ k₂` (full independence is not required by this record). -/
  hBandIndep : ∀ α X r s σ (k₁ k₂ : Fin (⌊X / bandLen⌋₊ + 1)), 1 ≤ X → k₁ ≠ k₂ →
    (probSpace α X).expect (fun ω => bandMass α X r s σ k₁ ω * bandMoment α X r s σ k₂ ω) =
      (probSpace α X).expect (fun ω => bandMass α X r s σ k₁ ω) *
        (probSpace α X).expect (fun ω => bandMoment α X r s σ k₂ ω)
  /-- Supplied scalar baseline functions `baseMass`, `baseMoment`, `baseR0` satisfying
  `hScalarRect` for `1 ≤ X` and mean identities `hMeanMassEq` / `hMeanMomentEq` for `1 ≤ X`
  (realizing them as mass, moment, and correlation of `P_0 = 1_{(0,X)} e^{-t/2}` is an intended
  specialization, external to this record). -/
  baseMass : ℝ → ℝ
  baseMoment : ℝ → ℝ
  baseR0 : ℝ → ℝ
  C_scalar : ℝ
  hScalarNonneg : 0 ≤ C_scalar
  hScalarRect : ∀ X, 1 ≤ X → baseMass X * baseMoment X - baseR0 X ≤ C_scalar * X
  /-- For `1 ≤ X`, supplied mean identities equating the summed expected `bandMass` and
  `bandMoment` to `baseMass X` and `baseMoment X` under `U.fixedSubspace = ⊥`. -/
  hMeanMassEq : U.fixedSubspace = ⊥ → ∀ α X r s σ, 1 ≤ X →
    (∑ k : Fin (⌊X / bandLen⌋₊ + 1),
      (probSpace α X).expect (fun ω => bandMass α X r s σ k ω)) = baseMass X
  hMeanMomentEq : U.fixedSubspace = ⊥ → ∀ α X r s σ, 1 ≤ X →
    (∑ k : Fin (⌊X / bandLen⌋₊ + 1),
      (probSpace α X).expect (fun ω => bandMoment α X r s σ k ω)) = baseMoment X
  /-- Supplied real observable `outcomeR α X r s σ` with integrability `hIntOutcomeR` and
  pointwise upper bound `hOutcomeAreaIneq` for `1 ≤ X`. -/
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
  /-- Supplied real function `profileLin α X r s σ` appearing in `hSumOutcomeExpectExpand`
  and vanishing for `1 ≤ X` under `U.fixedSubspace = ⊥` via `hLinZero`. -/
  profileLin : ℝ → ℝ → Fin d → Fin d → Bool → ℝ
  hLinZero : U.fixedSubspace = ⊥ → ∀ α X r s σ, 1 ≤ X → profileLin α X r s σ = 0
  /-- For `1 ≤ X`, supplied summed expected-correlation expansion at an arbitrary `frameBase p h` (intended
  realization via distinct-band expectation factorization and unitary trace averaging is external
  to this record; the paired `2 d²` real/imaginary sum yields the real part of the phase-modulated
  trace at each fixed lag before weighting, giving `(eta / 2)^2 * (M.fejerRamp α X).re`). -/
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

/-! ### 3. Lemma 3.2: `SU(2)` Elimination via Acyclic Induced Prime Estimates & Paper-Direction Torus -/

/-- Three-way classification tag (intended for the closed-subgroup trichotomy of `K_i ≤ SU(2)`). -/
inductive SU2SubgroupClass
  | finiteGroup
  | insideNormalizerOfTorus
  | fullSU2
  deriving DecidableEq

/-- Application context for Lemma 3.2 (strictly acyclic, upstream of Theorem 3.4; subgroup,
`Sym^4`, and cuspidality interpretations are external):
1. Takes `hInfinite` excluding `.finiteGroup` as input, combines the exponential unit from the
   induced prime estimates `(sym4Field i).induced` with separately supplied meromorphy, Euler,
   simple zeta pole and nonnegative-order laws (`hSym4Mero`, `hSym4ZetaMero`, `hSym4Euler`,
   `hSym4ZetaPole`, `hSym4HoloAt1`) and `hNormalizerModel` on the `.insideNormalizerOfTorus`
   branch to force `cls i = .fullSU2`.
2. Proves BOTH directions of the annihilator equivalence `annMeasured n ↔ resT n = 0`. -/
structure MonodromyImageAndTorusContext where
  r : ℕ
  c : ℕ
  K_i : Fin r → Type
  [instGroupK : ∀ i, Group (K_i i)]
  cls : Fin r → SU2SubgroupClass
  /-- Supplied exclusion of `.finiteGroup` (motivating arithmetic specialization: infinite
  non-CM RM monodromy). -/
  hInfinite : ∀ i : Fin r, cls i ≠ .finiteGroup
  /-- Supplied family of linear endomorphisms `sym4Act i : K_i i → ((Fin 5 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ))`
  (no group-homomorphism law or identification with `Sym^4(ℂ²)` is enforced by this record;
  `hNormalizerModel` constrains only the `.insideNormalizerOfTorus` branch). -/
  sym4Act : ∀ i : Fin r, K_i i → ((Fin 5 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ))
  /-- Supplied constraint on the `.insideNormalizerOfTorus` branch: each `sym4Act i g` acts as
  `sym4DiagAct ζ` or `sym4AntiDiagAct ζ` (motivating arithmetic specialization: `K_i ⊆ N(T)`
  acting on `Sym^4`). -/
  hNormalizerModel : ∀ i : Fin r, cls i = .insideNormalizerOfTorus →
    ∀ g : K_i i, ∃ ζ : ℂ, (sym4Act i g : (Fin 5 → ℂ) → (Fin 5 → ℂ)) = sym4DiagAct ζ ∨
      (sym4Act i g : (Fin 5 → ℂ) → (Fin 5 → ℂ)) = sym4AntiDiagAct ζ
  /-- Supplied `FieldPrimeContext` whose `.induced` prime estimates furnish the holomorphic
  exponential unit on `Re u > 1/2` (motivating arithmetic specialization: invariant-free `Sym^4`
  complement, upstream of Theorem 3.4). -/
  sym4Field : Fin r → FieldPrimeContext
  /-- Separately supplied abstract functions `L_sym4 i` and `zeta_sym4 i`, meromorphy on
  `Re u > 1/2`, and simple-pole order `-1` for `zeta_sym4 i` at `u = 1` (motivating arithmetic
  specialization: `Sym^4` and Dedekind zeta `L`-functions). -/
  L_sym4 : Fin r → ℂ → ℂ
  zeta_sym4 : Fin r → ℂ → ℂ
  hSym4Mero : ∀ i : Fin r, MeromorphicOn (L_sym4 i) (HalfPlaneGt ((1 : ℝ) / 2))
  hSym4ZetaMero : ∀ i : Fin r, MeromorphicOn (zeta_sym4 i) (HalfPlaneGt ((1 : ℝ) / 2))
  hSym4ZetaPole : ∀ i : Fin r, meromorphicOrderAt (zeta_sym4 i) 1 = (-1 : ℤ)
  /-- Separately supplied factorization on `Re u > 1` with exponent
  `finrank ℂ (linearFixedSubspace (sym4Act i))` (motivating arithmetic specialization: Prop. 2.1
  local matching and invariant-free `Sym^4` complement). -/
  hSym4Euler : ∀ i : Fin r, ∀ u ∈ HalfPlaneGt 1,
    L_sym4 i u = Complex.exp ((sym4Field i).induced.logEulerLimit u) *
      (zeta_sym4 i u) ^ (Module.finrank ℂ (linearFixedSubspace (sym4Act i)))
  /-- Separately supplied nonnegative meromorphic order of `L_sym4 i` at `u = 1` (motivating
  arithmetic specialization: cuspidal holomorphy of `Sym^4` at `u = 1`). -/
  hSym4HoloAt1 : ∀ i : Fin r, (0 : WithTop ℤ) ≤ meromorphicOrderAt (L_sym4 i) 1
  /-- Supplied abstract abelian-group character comparison data (motivating arithmetic
  specialization: CM torus character restriction in the paper's direction). -/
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
(cmMonomial_o ⊗ nonCMRep_o ⊗ rho_o)`), proves its trace at every positive return power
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
  /-- Global unitary representation of dimension `C.clifford.nonCMDim o` (not restricted to
  dimension `2`; trivial blocks have dimension `1` and symmetric-power blocks have varying
  dimensions) on the stabilizer pullback `H_stab o := (C.clifford.stab o).comap label`. -/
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

/-- All-representation Joint Sato--Tate context on ONE fixed compact group `K`, abstract finite
discrete quotient `Q` (with Galois interpretation external), left-invariant Haar expectation
`haarK`, and ONE fixed sample sequence
`samples x`:
- `hExactDecomp` expresses EVERY finite-dimensional continuous unitary representation character
  (with continuous trace) as an exact finite `ℕ`-linear combination of the supplied continuous
  class functions `irredChar` (the record does not require `irredChar j` or the indicator-expansion
  functions `χ i` on `Q` to be irreducible or genuine characters).
- Takes `PureTensorComparisonContext` instances (`repComp j i`, `trivComp i`) for the auxiliary
  products `(χ_i ∘ projQ) * irredChar j` and quotient functions `χ_i ∘ projQ` so the pointwise
  complement-trace subtraction `bD = χ_i(projQ(frob)) * irredChar j (frob) - invDim` AND the
  `JointSatoTateContext` sum identities `hAllCharSum` / `hTrivFieldSum` are DERIVED inside the
  proof via Clifford trace and rank identities plus `hComplementTrace`. -/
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
  /-- Theorem 3.4 `PureTensorComparisonContext` for each auxiliary product
  `(χ_i ∘ projQ) * irredChar j` and for each auxiliary quotient function `χ_i ∘ projQ`. -/
  repComp : IrredIdx → Fin numChars → PureTensorComparisonContext
  placeOf : ∀ (j : IrredIdx) (i : Fin numChars), Sample → (repComp j i).complementField.Place
  /-- The auxiliary product evaluated at `frobK v` equals the comparison trace at power one. -/
  hRepTraceK : ∀ (j : IrredIdx) (i : Fin numChars) (v : Sample),
    (repComp j i).clifford.traceK (placeOf j i v) 1 =
      χ i (projQ (frobK v)) * irredChar j (frobK v)
  /-- The Haar mean equals the numerical Clifford rank `clifford.invDimK` of the comparison.
  Identifying this number with a fixed-space dimension for the ambient `K` is external. -/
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

/-- Abstract `ℚ`-algebra realization record: an associative `ℚ`-algebra `A` with
finite-dimensional submodules `H d ≤ A` closed under degree-adding multiplication, `1 ∈ H 0`, and
a central submodule `deg2Lefschetz ≤ H 2` (identifying `A` with `H^*(Y, ℚ)`, `H d` with potential
Tate / `SL_2`-invariant cohomology in degree `d`, and `deg2Lefschetz` with Lefschetz `(1,1)`
divisor classes is an external geometric interpretation). -/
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
  /-- Centrality of `deg2Lefschetz` in `A` (motivated by even-degree Lefschetz `(1,1)`
  divisor classes in graded-commutative cohomology). -/
  hDeg2Central : ∀ ω ∈ deg2Lefschetz, ∀ a : A, ω * a = a * ω

attribute [instance] LabeledCopyRealizationContext.instRingA
attribute [instance] LabeledCopyRealizationContext.instAlgA
attribute [instance] LabeledCopyRealizationContext.instFinH

/-- `ℚ`-linear map in `T : (Fin (2 * q) → Fin 2) → ℚ` into `L.A` sending `T` to the
linear combination of `2q`-fold products in `L.A` of supplied elements
`gen : Fin (2 * q) → Fin 2 → L.A`. -/
def LabeledCopyRealizationContext.cupTensor (L : LabeledCopyRealizationContext)
    (q : ℕ) (gen : Fin (2 * q) → Fin 2 → L.A) :
    ((Fin (2 * q) → Fin 2) → ℚ) →ₗ[ℚ] L.A where
  toFun T := ∑ w : Fin (2 * q) → Fin 2, T w • (List.ofFn (fun i : Fin (2 * q) => gen i (w i))).prod
  map_add' T₁ T₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r T := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- Unified abstract `ℚ`-algebra labeled-copy descent context on ONE
`LabeledCopyRealizationContext` object: uses ring multiplication in `L.A` and the
`L.A`-valued linear map `L.cupTensor q (gen q ι)` in `hEvenKunnethCup` (ambient grading and
cohomology interpretations are external), and derives the alternating-product membership in
`AlgY (2 * q)` via innermost-arc induction without an `hAltToLefschetz` premise. -/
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
  /-- Supplied elements `gen q ι i b ∈ A` whose ordered pairwise alternating products land in
  `deg2Lefschetz` (`hGenPairLef`; degree-1 membership, generation, and `SL_2`-equivariance are
  external interpretations, not enforced by this record). -/
  nonCMIdx : ℕ → Type
  gen : ∀ q : ℕ, nonCMIdx q → Fin (2 * q) → Fin 2 → A
  hGenPairLef : ∀ q ι (i j : Fin (2 * q)), i < j →
    gen q ι i 0 * gen q ι j 1 - gen q ι i 1 * gen q ι j 0 ∈ deg2Lefschetz
  /-- Spanning family of possibly overlapping submodules of `H (2 * j)` with odd-index parity
  and even-piece inclusion (direct-sum, bidegree, and geometric interpretations are external). -/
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

/-- Abstract common Galois CM overfield interface for Lemma 4.3:
takes supplied overfield operations/equations forming `Y := normalClosure (cmLift fieldP)` and
`H' := compositum Y fieldB_nor` containing BOTH `P` and `B^{nor}` (actual number fields are
external). -/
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
  - Both local ratio functions `q = q_loc * (R_S / Γ_F)^e` and `q_dual = q_loc_dual * (R_S / Γ_F)^e`
    are assembled from the supplied holomorphic units `R_S`, `Γ_F`, `q_loc`, and `q_loc_dual`
    (their omitted-place, bad-place, and archimedean factor interpretations are external to this
    record), and `hEulerLocalRatio` / `hEulerLocalRatioDual` are then derived using
    `hLocalEulerMatch` and its dual, both comparison Euler identities, both incomplete-zeta
    identities, `hΛ_F_eq_Γζ`, `hZetaRightNe`, and the weight and rank matches.
- Specializes the 12-conjunct `theorem_4_1_completed_grh` directly onto `B`
  with field-identifier, signature, weight, invariant-rank, and factor-membership bindings
  (identifying the actual arithmetic fields, objects, and duals is external). -/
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
  /-- Supplied holomorphic unit `R_S` on `Re u > 0` satisfying `hCompZetaEq` and `hCompDualZetaEq`
  on `Re u > 1` (in arithmetic applications, `R_S` specializes to the omitted-place Euler product
  `∏_{v ∈ S} (1 - q_v^{-u})`, which is external to this record). -/
  R_S : ℂ → ℂ
  hRS_unit : HolomorphicUnitOn R_S (HalfPlaneGt 0)
  hCompZetaEq : ∀ u ∈ HalfPlaneGt 1, comp.zeta_incomplete u = R_S u * ζ_F u
  hCompDualZetaEq : ∀ u ∈ HalfPlaneGt 1, comp_dual.zeta_incomplete u = R_S u * ζ_F u
  hZetaRightNe : ∀ u ∈ HalfPlaneGt 1, ζ_F u ≠ 0
  /-- Supplied holomorphic units `q_loc`, `q_loc_dual` on `Re u > 0` satisfying the `Re u > 1`
  matching laws `hLocalEulerMatch` and `hLocalEulerMatchDual` (their interpretation as bad-place
  and archimedean factor ratios is external to this record). -/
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
  /-- Supplied holomorphic function `laplaceHol α` on `Re w > 0` agreeing with the real-part
  Laplace integral of `placeFejerRamp ∅ α` on real `z > 0` (`hLaplaceHolReal`) and matching
  `-Re(B'/B)(1/2 + z + α i)` on `z > 1 / 2` (`hFejerLaplaceRight`; equality for all `z > 0` is
  proved in Lean via Schwarz reflection, while constructing `laplaceHol` from fourth-degree ramp
  growth is external to this record). -/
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
