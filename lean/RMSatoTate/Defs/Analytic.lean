-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.LogDeriv
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import RMSatoTate.Defs.Core
public import RMSatoTate.Defs.Scope

/-!
# Complex-Analytic, Asymptotic, and Completed L-Function Definitions

Genuine Mathlib `ℂ`-analytic definitions and named external-input structures for:
- Theorem 2.2 on an ACTUAL unitary representation `U` with `U^H = 0`, using a finite local
  probability law (`supp`, `prob`, `∑ prob = 1`) defining the expected Frobenius traces
  `b p j := E_p Tr U(h_p^j)`, and an ACTUAL `SubmodularCost Profile` lattice.
- Corollary 2.3 with `hInducedOrbit` restricted to retained rational primes `p` and `1 ≤ m`.
- Theorem 3.4 with a finite-dimensional equivariant embedding `emb : M_space ↪ Ind_space`
  whose fixed-subspace finrank AND local Frobenius operator power traces (`frobElemM`) match
  `expectedInvDim` and `clifford.traceK`, proving `IsCompletelyReducible actM` and constructing
  `continuedL` on `Re u > 1 / 2` from agreement ONLY on `Re u > 1`.
- Theorem 3.5 on a compact topological group `K` with a normalized, left-translation-invariant
  `ℂ`-linear Haar expectation `haarK : C(K, ℂ) →ₗ[ℂ] ℂ`, a family of continuous class functions
  `charK : CharIdx → C(K, ℂ)` whose complex linear span is uniformly dense in continuous class
  functions (`hCharDense`; not required by the record to be genuine characters), auxiliary
  indicator-expansion functions `χ i` on `Q`, and Corollary 2.3 comparisons
  on one fixed sample sequence `samples x` — deriving conditional Haar equidistribution for
  every continuous class function `f : C(K, ℂ)` when `C` is nonempty, and pushforward along
  a continuous surjective compact-group homomorphism `φ : K →* G'` (identifying geometric forms
  with such compact quotients is external).
- Theorem 3.6 instantiating Theorem 3.4 at weight `2j`.
- Theorem 4.1 with `BrauerProductData` on an abstract finite group `GalH'` with `fixedField` laws
  (Galois interpretation is external) binding `fieldK b := fixedField (subJ b)`,
  canonical `LinearMap.trace ℂ R.V_tau` and induced characters, strict `D = F` field ID +
  signature binding, ordinary `ζ_F` Hadamard + `Γ_F`, open-strip ERH, local factor ratio
  ONLY on `Re u > 1`, and entire `toMeromorphicNFOn` continued quotient.
-/

@[expose] public section

open scoped BigOperators
open Filter MeasureTheory

namespace RMSatoTate.Defs

def HalfPlaneGt (σ : ℝ) : Set ℂ :=
  {u : ℂ | σ < u.re}

def HalfPlaneLt (σ : ℝ) : Set ℂ :=
  {u : ℂ | u.re < σ}

def CriticalLine : Set ℂ :=
  {u : ℂ | u.re = (1 : ℝ) / 2}

def HolomorphicUnitOn (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ ∀ u ∈ U, f u ≠ 0

def IsCompletelyReducible {G V : Type*} [AddCommGroup V] [Module ℂ V]
    (act : G → (V →ₗ[ℂ] V)) : Prop :=
  ∀ W : Submodule ℂ V, (∀ g : G, W.map (act g) ≤ W) →
    ∃ W' : Submodule ℂ V, (∀ g : G, W'.map (act g) ≤ W') ∧ IsCompl W W'

/-! ### Canonical cutoffs and sums for Theorem 2.2 -/

def retainedPrimesLe (isRetained : ℕ → Prop) [DecidablePred isRetained] (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ isRetained p)

noncomputable def canonicalFejerRamp (isRetained : ℕ → Prop) [DecidablePred isRetained]
    (b : ℕ → ℕ → ℂ) (α X : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe isRetained ⌊Real.exp X⌋₊,
    ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
      if (j : ℝ) * Real.log (p : ℝ) < X then
        (((X - (j : ℝ) * Real.log (p : ℝ)) * Real.log (p : ℝ) : ℝ) : ℂ) *
          b p j *
          Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) *
            (((j : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))
      else 0

noncomputable def canonicalPrimePowSum (isRetained : ℕ → Prop) [DecidablePred isRetained]
    (b : ℕ → ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe isRetained ⌊x⌋₊,
    ∑ j ∈ Finset.Icc 1 (⌊Real.log x / Real.log 2⌋₊ + 1),
      if (p : ℝ) ^ j ≤ x then ((Real.log (p : ℝ) : ℝ) : ℂ) * b p j else 0

noncomputable def canonicalPrimeLogSum (isRetained : ℕ → Prop) [DecidablePred isRetained]
    (b : ℕ → ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe isRetained ⌊x⌋₊, ((Real.log (p : ℝ) : ℝ) : ℂ) * b p 1

noncomputable def canonicalHigherPowSum (isRetained : ℕ → Prop) [DecidablePred isRetained]
    (b : ℕ → ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe isRetained ⌊x⌋₊,
    ∑ j ∈ Finset.Icc 2 (⌊Real.log x / Real.log 2⌋₊ + 1),
      if (p : ℝ) ^ j ≤ x then ((Real.log (p : ℝ) : ℝ) : ℂ) * b p j else 0

noncomputable def canonicalPrimeSum (isRetained : ℕ → Prop) [DecidablePred isRetained]
    (b : ℕ → ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe isRetained ⌊x⌋₊, b p 1

noncomputable def canonicalLogEulerPartial (isRetained : ℕ → Prop) [DecidablePred isRetained]
    (b : ℕ → ℕ → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ retainedPrimesLe isRetained N,
    ∑ j ∈ Finset.Icc 1 N,
      b p j * ((p : ℂ) ^ (-((j : ℂ) * s))) / (j : ℂ)

structure PrimeEstimateContext where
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
  eps : ℝ
  hEpsPos : 0 < eps
  Profile : Type
  [instDistLat : DistribLattice Profile]
  [instOrderBot : OrderBot Profile]
  submod : SubmodularCost Profile
  numSlots : ℝ → ℝ → ℕ
  profileP : ℝ → ℝ → Profile
  slotJ : ∀ α X, Fin (numSlots α X) → Profile
  hSlotDisj : ∀ α X, Pairwise (fun i j => slotJ α X i ⊓ slotJ α X j = ⊥)
  profileR : ℝ → ℝ → ℝ
  profileMassMoment : ℝ → ℝ → ℝ
  profileR0 : ℝ → ℝ → ℝ
  profileLin : ℝ → ℝ → ℝ
  hAreaIneq : ∀ α X, 1 ≤ X →
    profileR α X ≤ profileMassMoment α X +
      ∑ k : Fin (numSlots α X), submod.cost (profileP α X ⊓ slotJ α X k)
  hQuadExpand : ∀ α X, 1 ≤ X →
    profileR α X = profileR0 α X + 2 * eps * profileLin α X +
      eps ^ 2 * (canonicalFejerRamp isRetainedPrime
        (fun p j => ∑ h ∈ supp p, (prob p h : ℂ) * Matrix.trace (U.ρ (h ^ j))) α X).re
  hLinZero : U.fixedSubspace = ⊥ → ∀ α X, 1 ≤ X → profileLin α X = 0
  C_scalar : ℝ
  hScalarNonneg : 0 ≤ C_scalar
  hScalarRect : ∀ α X, 1 ≤ X → profileMassMoment α X - profileR0 α X ≤ C_scalar * X
  C_cost : ℝ
  hCostNonneg : 0 ≤ C_cost
  hProfilePlusSlotsCost : ∀ α X, 1 ≤ X →
    submod.cost (profileP α X) + ∑ k : Fin (numSlots α X), submod.cost (slotJ α X k) ≤
      C_cost * X * Real.log (2 + |α|)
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

attribute [instance] PrimeEstimateContext.instDecRetained
attribute [instance] PrimeEstimateContext.instGroupH
attribute [instance] PrimeEstimateContext.instDistLat
attribute [instance] PrimeEstimateContext.instOrderBot

def PrimeEstimateContext.b (E : PrimeEstimateContext) (p j : ℕ) : ℂ :=
  ∑ h ∈ E.supp p, (E.prob p h : ℂ) * Matrix.trace (E.U.ρ (h ^ j))

noncomputable def PrimeEstimateContext.fejerRamp (E : PrimeEstimateContext) (α X : ℝ) : ℂ :=
  canonicalFejerRamp E.isRetainedPrime E.b α X

noncomputable def PrimeEstimateContext.primePowSum (E : PrimeEstimateContext) (x : ℝ) : ℂ :=
  canonicalPrimePowSum E.isRetainedPrime E.b x

noncomputable def PrimeEstimateContext.primeSum (E : PrimeEstimateContext) (x : ℝ) : ℂ :=
  canonicalPrimeSum E.isRetainedPrime E.b x

noncomputable def PrimeEstimateContext.logEulerPartial (E : PrimeEstimateContext) (N : ℕ) (s : ℂ) :
    ℂ :=
  canonicalLogEulerPartial E.isRetainedPrime E.b N s

/-! ### Section 2.2 / Cor. 2.3: Orbit-reindexed place sums and arbitrary finite deletions -/

structure FieldPrimeContext where
  degD : ℕ
  hDegPos : 1 ≤ degD
  induced : PrimeEstimateContext
  Place : Type
  [instDecEqPlace : DecidableEq Place]
  ratPrime : Place → ℕ
  resDeg : Place → ℕ
  hResDegPos : ∀ v : Place, 1 ≤ resDeg v
  placesAbove : ℕ → Finset Place
  hPlacesRatPrime : ∀ p, ∀ v ∈ placesAbove p, ratPrime v = p
  hPlacesCard : ∀ p, (placesAbove p).card ≤ degD
  bD : Place → ℕ → ℂ
  traceBound : ℝ
  hTraceBoundNonneg : 0 ≤ traceBound
  hTraceBound : ∀ v j, ‖bD v j‖ ≤ traceBound
  hInducedOrbit : ∀ p, Nat.Prime p → induced.isRetainedPrime p → ∀ m, 1 ≤ m →
    induced.b p m =
      ∑ v ∈ placesAbove p,
        if resDeg v ∣ m then (resDeg v : ℂ) * bD v (m / resDeg v) else 0
  hPlaceHigherBound :
    (fun x : ℝ =>
      ∑ p ∈ retainedPrimesLe induced.isRetainedPrime ⌊x⌋₊,
        ∑ v ∈ placesAbove p,
          ∑ j ∈ Finset.Icc 2 (⌊Real.log x / Real.log 2⌋₊ + 1),
            if ((p ^ resDeg v : ℕ) : ℝ) ^ j ≤ x then
              ((Real.log ((p ^ resDeg v : ℕ) : ℝ) : ℝ) : ℂ) * bD v j
            else 0)
      =O[atTop] (fun x : ℝ => (degD : ℝ) * Real.sqrt x)
  hPlacePartialSum :
    (fun x : ℝ =>
      ∑ p ∈ retainedPrimesLe induced.isRetainedPrime ⌊x⌋₊,
        ∑ v ∈ placesAbove p,
          if ((p ^ resDeg v : ℕ) : ℝ) ≤ x then
            ((Real.log ((p ^ resDeg v : ℕ) : ℝ) : ℝ) : ℂ) * bD v 1
          else 0)
      =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) →
    (fun x : ℝ =>
      ∑ p ∈ retainedPrimesLe induced.isRetainedPrime ⌊x⌋₊,
        ∑ v ∈ placesAbove p,
          if ((p ^ resDeg v : ℕ) : ℝ) ≤ x then bD v 1 else 0)
      =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x))
  deletedLogLimit : Finset Place → ℂ → ℂ
  hDeletedLogLimit : ∀ S' : Finset Place,
    (∀ K : Set ℂ, K ⊆ HalfPlaneGt ((1 : ℝ) / 2) → IsCompact K →
      TendstoUniformlyOn
        (fun N s =>
          ∑ p ∈ retainedPrimesLe induced.isRetainedPrime N,
            ∑ v ∈ (placesAbove p).filter (fun v => v ∈ S'),
              ∑ j ∈ Finset.Icc 1 N,
                if j * resDeg v ≤ N then
                  bD v j * (((p ^ resDeg v : ℕ) : ℂ) ^ (-((j : ℂ) * s))) / (j : ℂ)
                else 0)
        (deletedLogLimit S') atTop K) ∧
    DifferentiableOn ℂ (deletedLogLimit S') (HalfPlaneGt ((1 : ℝ) / 2))

attribute [instance] FieldPrimeContext.instDecEqPlace

def FieldPrimeContext.placeNorm (F : FieldPrimeContext) (v : F.Place) : ℕ :=
  (F.ratPrime v) ^ (F.resDeg v)

noncomputable def FieldPrimeContext.placeFejerRamp (F : FieldPrimeContext)
    (S' : Finset F.Place) (α X : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊Real.exp X⌋₊,
    ∑ v ∈ (F.placesAbove p).filter (fun v => v ∉ S'),
      ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
        if j * F.resDeg v ≤ ⌊X / Real.log 2⌋₊ + 1 ∧ (j : ℝ) * Real.log ((p ^ F.resDeg v : ℕ) : ℝ) < X then
          (((X - (j : ℝ) * Real.log ((p ^ F.resDeg v : ℕ) : ℝ)) *
            Real.log ((p ^ F.resDeg v : ℕ) : ℝ) : ℝ) : ℂ) *
            F.bD v j *
            Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) *
              (((j : ℝ) * Real.log ((p ^ F.resDeg v : ℕ) : ℝ) : ℝ) : ℂ))
        else 0

noncomputable def FieldPrimeContext.placePowSum (F : FieldPrimeContext)
    (S' : Finset F.Place) (x : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊x⌋₊,
    ∑ v ∈ (F.placesAbove p).filter (fun v => v ∉ S'),
      ∑ j ∈ Finset.Icc 1 (⌊Real.log x / Real.log 2⌋₊ + 1),
        if j * F.resDeg v ≤ ⌊Real.log x / Real.log 2⌋₊ + 1 ∧ ((p ^ F.resDeg v : ℕ) : ℝ) ^ j ≤ x then
          ((Real.log ((p ^ F.resDeg v : ℕ) : ℝ) : ℝ) : ℂ) * F.bD v j
        else 0

noncomputable def FieldPrimeContext.placePrimeSum (F : FieldPrimeContext)
    (S' : Finset F.Place) (x : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊x⌋₊,
    ∑ v ∈ (F.placesAbove p).filter (fun v => v ∉ S'),
      if ((p ^ F.resDeg v : ℕ) : ℝ) ≤ x then F.bD v 1 else 0

noncomputable def FieldPrimeContext.placeLogEulerPartial (F : FieldPrimeContext)
    (S' : Finset F.Place) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime N,
    ∑ v ∈ (F.placesAbove p).filter (fun v => v ∉ S'),
      ∑ j ∈ Finset.Icc 1 N,
        if j * F.resDeg v ≤ N then
          F.bD v j * (((p ^ F.resDeg v : ℕ) : ℂ) ^ (-((j : ℂ) * s))) / (j : ℂ)
        else 0

/-! ### Section 3.3: Pure tensor comparison (Theorem 3.4) and Joint Sato--Tate (Theorem 3.5) -/

def linearFixedSubspace {G V : Type*} [AddCommGroup V] [Module ℂ V]
    (act : G → (V →ₗ[ℂ] V)) : Submodule ℂ V where
  carrier := {x : V | ∀ g : G, act g x = x}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero (act g)
  smul_mem' r _ ha g := by rw [map_smul, ha g]

structure PureTensorComparisonContext where
  scope : MarkedFamilyScope
  parity : DoubleCoverWeightContext
  G_alg : Type
  [instGroupGAlg : Group G_alg]
  M_space : Type
  [instAddM : AddCommGroup M_space]
  [instModM : Module ℂ M_space]
  [instFinM : FiniteDimensional ℂ M_space]
  Ind_space : Type
  [instAddInd : AddCommGroup Ind_space]
  [instModInd : Module ℂ Ind_space]
  actM : G_alg → (M_space →ₗ[ℂ] M_space)
  hActMOne : ∀ x, actM 1 x = x
  hActMMul : ∀ g h x, actM (g * h) x = actM g (actM h x)
  actInd : G_alg → (Ind_space →ₗ[ℂ] Ind_space)
  hActIndOne : ∀ x, actInd 1 x = x
  hActIndMul : ∀ g h x, actInd (g * h) x = actInd g (actInd h x)
  emb : M_space →ₗ[ℂ] Ind_space
  hEmbInj : Function.Injective emb
  hEmbEquiv : ∀ g x, emb (actM g x) = actInd g (emb x)
  hIndReductive : IsCompletelyReducible actInd
  hFixedDimMatch :
    Module.finrank ℂ (linearFixedSubspace actM) = expectedInvDim parity.w parity.evenInvDim
  complementField : FieldPrimeContext
  clifford : CliffordOrbitContext complementField.Place
  /-- Local Frobenius group elements `frobElemM v ∈ G_alg` whose actual `actM`-power traces
  match `clifford.traceK`. -/
  frobElemM : complementField.Place → G_alg
  hLocalTraceMatch : ∀ (v : complementField.Place) (j : ℕ), 1 ≤ j →
    LinearMap.trace ℂ M_space (actM ((frobElemM v) ^ j)) = clifford.traceK v j
  hInvDimMatch : clifford.invDimK = expectedInvDim parity.w parity.evenInvDim
  hComplementTrace : ∀ (v : complementField.Place) (j : ℕ), 1 ≤ j →
    complementField.bD v j = clifford.traceH v j - (clifford.invDimH : ℂ)
  L_incomplete : ℂ → ℂ
  zeta_incomplete : ℂ → ℂ
  hZeta_mero : MeromorphicOn zeta_incomplete (HalfPlaneGt ((1 : ℝ) / 2))
  hEulerAbsoluteConv : ∀ u ∈ HalfPlaneGt 1,
    L_incomplete (u + (parity.w : ℂ) / 2) =
      Complex.exp (complementField.induced.logEulerLimit u) *
        (zeta_incomplete u) ^ (expectedInvDim parity.w parity.evenInvDim)

attribute [instance] PureTensorComparisonContext.instGroupGAlg
attribute [instance] PureTensorComparisonContext.instAddM
attribute [instance] PureTensorComparisonContext.instModM
attribute [instance] PureTensorComparisonContext.instFinM
attribute [instance] PureTensorComparisonContext.instAddInd
attribute [instance] PureTensorComparisonContext.instModInd

noncomputable def PureTensorComparisonContext.normalizedUnit
    (C : PureTensorComparisonContext) (u : ℂ) : ℂ :=
  Complex.exp (C.complementField.induced.logEulerLimit u)

noncomputable def PureTensorComparisonContext.continuedL
    (C : PureTensorComparisonContext) (u : ℂ) : ℂ :=
  C.normalizedUnit u * (C.zeta_incomplete u) ^ (expectedInvDim C.parity.w C.parity.evenInvDim)

/-- A function on a group `K` is a class function (constant on conjugacy classes). -/
def IsClassFunction {K : Type*} [Group K] (f : K → ℂ) : Prop :=
  ∀ g k : K, f (g * k * g⁻¹) = f k

/-- Joint Sato--Tate context (Theorem 3.5, `cmp:joint`) on ONE fixed compact topological group `K`,
abstract finite discrete quotient `Q` (with Galois interpretation external), conjugation-invariant
`C : Finset Q` with auxiliary indicator-expansion functions `χ i : Q → ℂ`, normalized
left-translation-invariant Haar expectation `haarK : C(K, ℂ) →ₗ[ℂ] ℂ`, and ONE fixed sample
sequence `samples x`:
supplies the Corollary 2.3 comparison `hAllCharSum` for each function `charK j` in a family of
continuous class functions whose complex linear span is uniformly dense in continuous class
functions (`hCharClass`, `hCharDense`; not required by the record to be genuine characters) on that
same fixed sample sequence, proves quantitative `O(√x log(2x))` discrepancy bounds (after
subtracting the Haar main term) for finite linear combinations of `charK j` and count
`piDC - muC * piD`, and proves conditional Haar equidistribution for every continuous class
function `f : C(K, ℂ)` when the conditioning class `C` is nonempty (given the typed inputs). -/
structure JointSatoTateContext where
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
  /-- Family of continuous class functions on `K` whose complex linear span is uniformly dense in
  continuous class functions (`hCharDense`; not required by the record to be characters), with
  Corollary 2.3 prime-sum comparisons on the SAME fixed `samples` and `haarK` for each `j` and `i`. -/
  CharIdx : Type
  charK : CharIdx → C(K, ℂ)
  hCharClass : ∀ j : CharIdx, IsClassFunction (charK j)
  hCharDense : ∀ (f : C(K, ℂ)), IsClassFunction f → ∀ (ε : ℝ), 0 < ε →
    ∃ (s : Finset CharIdx) (c : CharIdx → ℂ),
      ∀ k : K, ‖f k - ∑ j ∈ s, c j * charK j k‖ ≤ ε
  charField : CharIdx → Fin numChars → FieldPrimeContext
  hAllCharSum : ∀ (j : CharIdx) (i : Fin numChars) (x : ℝ),
    (∑ v ∈ samples x, χ i (projQ (frobK v)) * charK j (frobK v)) =
      (((samples x).card : ℝ) : ℂ) *
        haarK (⟨fun k => χ i (projQ k),
          (continuous_of_discreteTopology (f := χ i)).comp hProjCont⟩ * charK j) +
      (charField j i).placePrimeSum ∅ x
  trivField : Fin numChars → FieldPrimeContext
  hTrivFieldSum : ∀ (i : Fin numChars) (x : ℝ),
    (∑ v ∈ samples x, χ i (projQ (frobK v))) =
      (((samples x).card : ℝ) : ℂ) *
        haarK ⟨fun k => χ i (projQ k),
          (continuous_of_discreteTopology (f := χ i)).comp hProjCont⟩ +
      (trivField i).placePrimeSum ∅ x
  hPiDGrowth :
    Tendsto (fun x : ℝ => Real.sqrt x * Real.log (2 * x) / ((samples x).card : ℝ)) atTop (nhds 0)
  hPiDPos : ∀ᶠ x in atTop, (0 : ℝ) < ((samples x).card : ℝ)

attribute [instance] JointSatoTateContext.instGroupK
attribute [instance] JointSatoTateContext.instTopK
attribute [instance] JointSatoTateContext.instCompactK
attribute [instance] JointSatoTateContext.instTopGroupK
attribute [instance] JointSatoTateContext.instGroupQ
attribute [instance] JointSatoTateContext.instFintypeQ
attribute [instance] JointSatoTateContext.instDecEqQ
attribute [instance] JointSatoTateContext.instTopQ
attribute [instance] JointSatoTateContext.instDiscQ
attribute [instance] JointSatoTateContext.instDecEqSample

def JointSatoTateContext.indicatorCont (J : JointSatoTateContext) : C(J.K, ℂ) :=
  ⟨fun k => if J.projQ k ∈ J.C then 1 else 0,
    (continuous_of_discreteTopology (f := fun q : J.Q => if q ∈ J.C then (1 : ℂ) else 0)).comp
      J.hProjCont⟩

def JointSatoTateContext.piD (J : JointSatoTateContext) (x : ℝ) : ℝ :=
  ((J.samples x).card : ℝ)

def JointSatoTateContext.piDC (J : JointSatoTateContext) (x : ℝ) : ℝ :=
  (((J.samples x).filter (fun v => J.projQ (J.frobK v) ∈ J.C)).card : ℝ)

def JointSatoTateContext.charSumC (J : JointSatoTateContext) (f : C(J.K, ℂ)) (x : ℝ) : ℂ :=
  ∑ v ∈ (J.samples x).filter (fun v => J.projQ (J.frobK v) ∈ J.C), f (J.frobK v)

noncomputable def JointSatoTateContext.muC (J : JointSatoTateContext) : ℝ :=
  (J.C.card : ℝ) / (Fintype.card J.Q : ℝ)

noncomputable def JointSatoTateContext.haarIntegral (J : JointSatoTateContext)
    (f : C(J.K, ℂ)) : ℂ :=
  J.haarK (J.indicatorCont * f)

/-- Continuous sampled pushforward context along a continuous surjective homomorphism
`φ : base.K →* G'` onto a compact group `G'`: transfers conditional Haar equidistribution
(when `base.C` is nonempty) to every continuous class function `f : C(G', ℂ)` (identifying
products, powers, and geometrically isogenous forms with `φ` is external). -/
structure FormPushforwardContext where
  base : JointSatoTateContext
  G' : Type
  [instGroupG' : Group G']
  [instTopG' : TopologicalSpace G']
  [instCompactG' : CompactSpace G']
  [instTopGroupG' : IsTopologicalGroup G']
  φ : base.K →* G'
  hCont : Continuous φ
  hSurj : Function.Surjective φ

attribute [instance] FormPushforwardContext.instGroupG'
attribute [instance] FormPushforwardContext.instTopG'
attribute [instance] FormPushforwardContext.instCompactG'
attribute [instance] FormPushforwardContext.instTopGroupG'

def FormPushforwardContext.formCharSumC (P : FormPushforwardContext)
    (f : C(P.G', ℂ)) (x : ℝ) : ℂ :=
  ∑ v ∈ (P.base.samples x).filter (fun v => P.base.projQ (P.base.frobK v) ∈ P.base.C),
    f (P.φ (P.base.frobK v))

noncomputable def FormPushforwardContext.pushforwardHaarC (P : FormPushforwardContext)
    (f : C(P.G', ℂ)) : ℂ :=
  P.base.haarK (P.base.indicatorCont * f.comp ⟨P.φ, P.hCont⟩)

/-! ### Section 3.4: Strong Tate instantiating Theorem 3.4 directly (Theorem 3.6) -/

structure StrongTateAnalyticContext where
  j : ℕ
  comp : PureTensorComparisonContext
  hWeightEq : comp.parity.w = (2 * j : ℤ)
  hZetaPole1 : meromorphicOrderAt comp.zeta_incomplete 1 = (-1 : ℤ)

/-! ### Section 4: Abel--Laplace, Hadamard boundary, signed Brauer product, and Theorem 4.1 -/

structure AbelLaplaceContext where
  C : ℂ → ℂ
  B : ℂ → ℂ
  α : ℝ
  P : ℝ → ℂ
  K : ℝ
  hC_mero : MeromorphicAt C ((1 : ℂ) / 2 + (α : ℂ) * Complex.I)
  hC_ne_top : meromorphicOrderAt C ((1 : ℂ) / 2 + (α : ℂ) * Complex.I) ≠ ⊤
  hLocalUnit : ∃ q : ℂ → ℂ,
    AnalyticAt ℂ q ((1 : ℂ) / 2 + (α : ℂ) * Complex.I) ∧
    q ((1 : ℂ) / 2 + (α : ℂ) * Complex.I) ≠ 0 ∧
    C =ᶠ[nhdsWithin ((1 : ℂ) / 2 + (α : ℂ) * Complex.I) {((1 : ℂ) / 2 + (α : ℂ) * Complex.I)}ᶜ]
      (fun u => q u * B u)
  hP_integrable : ∀ z : ℝ, 0 < z →
    IntegrableOn (fun X : ℝ => Real.exp (-z * X) * (P X).re) (Set.Ioi (0 : ℝ))
  hP_upper : ∀ X : ℝ, 0 ≤ X → (P X).re ≤ K * X
  hLaplace : ∀ z : ℝ, 0 < z →
    (-(deriv B ((1 : ℂ) / 2 + (z : ℂ) + (α : ℂ) * Complex.I) /
      B ((1 : ℂ) / 2 + (z : ℂ) + (α : ℂ) * Complex.I))).re =
    z ^ 2 * ∫ X in Set.Ioi (0 : ℝ), Real.exp (-z * X) * (P X).re

structure HadamardBoundaryContext where
  ζ : ℂ → ℂ
  t : ℝ
  ht : t ≠ 0
  hMero1 : MeromorphicAt ζ 1
  hSimplePole1 : meromorphicOrderAt ζ 1 = (-1 : ℤ)
  hAnalyticT : AnalyticAt ℂ ζ (1 + (t : ℂ) * Complex.I)
  hAnalytic2T : AnalyticAt ℂ ζ (1 + (2 * t : ℂ) * Complex.I)
  hTrigIneq : ∀ᶠ σ : ℝ in nhdsWithin 1 (Set.Ioi 1),
    (1 : ℝ) ≤ ‖ζ (σ : ℂ)‖ ^ 3 * ‖ζ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
      ‖ζ ((σ : ℂ) + (2 * t : ℂ) * Complex.I)‖

structure BrauerProductData (R : PairRepresentationData) (A : SimultaneousAutomorphyContext) where
  GalH' : Type
  [instGroupGalH' : Group GalH']
  [instFintypeGalH' : Fintype GalH']
  [instDecEqGalH' : DecidableEq GalH']
  resH' : GalH' →* R.GalP
  hResH'Surj : Function.Surjective resH'
  fixedField : Subgroup GalH' → A.FieldId
  hFixedTop : fixedField ⊤ = A.fieldF
  hFixedBot : fixedField ⊥ = A.fieldH'
  hFixedAnti : ∀ {J₁ J₂ : Subgroup GalH'}, J₁ ≤ J₂ → A.subField (fixedField J₂) (fixedField J₁)
  numFactors : ℕ
  d : Fin numFactors → ℤ
  subJ : Fin numFactors → Subgroup GalH'
  [instDecMemJ : ∀ b, DecidablePred (· ∈ subJ b)]
  charJ : ∀ b, subJ b →* ℂˣ
  hBrauerChar : ∀ g : GalH',
    LinearMap.trace ℂ R.V_tau (R.τ_P (resH' g)) =
      ∑ b : Fin numFactors, (d b : ℂ) *
        (((Fintype.card (subJ b) : ℂ)⁻¹) *
          ∑ x : GalH', if h : x⁻¹ * g * x ∈ subJ b then (charJ b ⟨x⁻¹ * g * x, h⟩ : ℂ) else 0)
  hSolv : ∀ b, A.isSolvableBelow (fixedField (subJ b))
  factor : Fin numFactors → ℂ → ℂ
  factorDual : Fin numFactors → ℂ → ℂ
  factorEps : Fin numFactors → ℂ → ℂ
  hFactorMero : ∀ b, A.hasCuspidalRealization (fixedField (subJ b)) → MeromorphicOn (factor b) Set.univ
  hFactorDualMero : ∀ b, A.hasCuspidalRealization (fixedField (subJ b)) → MeromorphicOn (factorDual b) Set.univ
  hFactorEpsUnit : ∀ b, A.hasCuspidalRealization (fixedField (subJ b)) → HolomorphicUnitOn (factorEps b) Set.univ
  hFactorFuncEq : ∀ b, A.hasCuspidalRealization (fixedField (subJ b)) →
    ∀ u : ℂ, factor b u = factorEps b u * factorDual b (1 - u)

attribute [instance] BrauerProductData.instGroupGalH'
attribute [instance] BrauerProductData.instFintypeGalH'
attribute [instance] BrauerProductData.instDecEqGalH'
attribute [instance] BrauerProductData.instDecMemJ

def BrauerProductData.fieldK {R : PairRepresentationData} {A : SimultaneousAutomorphyContext}
    (B : BrauerProductData R A) (b : Fin B.numFactors) : A.FieldId :=
  B.fixedField (B.subJ b)

noncomputable def BrauerProductData.Λ {R : PairRepresentationData} {A : SimultaneousAutomorphyContext}
    (B : BrauerProductData R A) (u : ℂ) : ℂ :=
  ∏ b : Fin B.numFactors, (B.factor b u) ^ (B.d b)

noncomputable def BrauerProductData.Λ_dual {R : PairRepresentationData} {A : SimultaneousAutomorphyContext}
    (B : BrauerProductData R A) (u : ℂ) : ℂ :=
  ∏ b : Fin B.numFactors, (B.factorDual b u) ^ (B.d b)

noncomputable def BrauerProductData.ε {R : PairRepresentationData} {A : SimultaneousAutomorphyContext}
    (B : BrauerProductData R A) (u : ℂ) : ℂ :=
  ∏ b : Fin B.numFactors, (B.factorEps b u) ^ (B.d b)

structure CompletedLFunctionContext where
  rep : PairRepresentationData
  automorphy : SimultaneousAutomorphyContext
  hAutomorphyScope : automorphy.scope = rep.scope
  brauer : BrauerProductData rep automorphy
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
  q : ℂ → ℂ
  q_dual : ℂ → ℂ
  hq_unit : HolomorphicUnitOn q (HalfPlaneGt 0)
  hq_dual_unit : HolomorphicUnitOn q_dual (HalfPlaneGt 0)
  hEulerLocalRatio : ∀ u ∈ HalfPlaneGt 1,
    brauer.Λ u / (Λ_F u) ^ rep.invariantDim = q u * comp.normalizedUnit u
  hEulerLocalRatioDual : ∀ u ∈ HalfPlaneGt 1,
    brauer.Λ_dual u / (Λ_F u) ^ rep.invariantDim = q_dual u * comp_dual.normalizedUnit u
  hFejerInt : ∀ α : ℝ, ∀ z : ℝ, 0 < z →
    IntegrableOn (fun X : ℝ => Real.exp (-z * X) * (comp.complementField.placeFejerRamp ∅ α X).re)
      (Set.Ioi (0 : ℝ))
  hFejerSmallX : ∀ α : ℝ, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ X : ℝ, 0 ≤ X → X < 1 →
    (comp.complementField.placeFejerRamp ∅ α X).re ≤ C₀ * X
  hFejerLaplace : ∀ α : ℝ, ∀ z : ℝ, 0 < z →
    (-(deriv comp.normalizedUnit ((1 : ℂ) / 2 + (z : ℂ) + (α : ℂ) * Complex.I) /
      comp.normalizedUnit ((1 : ℂ) / 2 + (z : ℂ) + (α : ℂ) * Complex.I))).re =
    z ^ 2 * ∫ X in Set.Ioi (0 : ℝ),
      Real.exp (-z * X) * (comp.complementField.placeFejerRamp ∅ α X).re

noncomputable def CompletedLFunctionContext.rawQuotient
    (C : CompletedLFunctionContext) (u : ℂ) : ℂ :=
  C.brauer.Λ u / (C.Λ_F u) ^ C.rep.invariantDim

noncomputable def CompletedLFunctionContext.continuedQuotient
    (C : CompletedLFunctionContext) : ℂ → ℂ :=
  toMeromorphicNFOn C.rawQuotient Set.univ

end RMSatoTate.Defs
