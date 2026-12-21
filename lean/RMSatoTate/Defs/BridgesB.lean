-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import RMSatoTate.Defs.Analytic
public import RMSatoTate.Defs.Applications
public import RMSatoTate.Defs.Core

/-!
# Paper-Specific Deduction Bridges (Section 2 & Theorem 3.4 Descent)

Definitions for three paper-specific deduction bridges closing the remaining arithmetic
identifications in Section 2 and Section 3.3:

1. **Bridge B1 (Proposition 2.1 — Ordered-Line Return & Simultaneous Eigenvalue Transport):**
   Diagonalized quadratic CM field action (`DiagonalizedCMField`), `2 × 2` diagonal and
   anti-diagonal matrices (`diag2`, `antiDiag2`), special-fibre centralizer dimension
   saturation (`SpecialFibreCentralizerData`), and `MarkedCliffordTransportContext` linking
   `MarkedRestrictionCrossing` + `CommutesWithGaloisEndo` + coset-lift transport directly
   to `CliffordOrbitContext` (`hStepConj` and `hFirstReturnCMAgree`).
2. **Bridge B2 (Theorem 2.2 Distinct-Band Independence & Corollary 2.3 Induced Orbit Law):**
   - Left- and right-invariant `GroupHaarExpectation` on an arbitrary group `H` and
     `IndependentBandProfileData`, deriving `ManyIntervalProfileContext.hSumOutcomeExpectExpand`
     and `hLinZero` from `bandLen < Real.log 2`, pointwise distinct-band independence,
     `U.fixedSubspace = ⊥`, and `2 d²` unitary frame invariance.
   - Explicit finite-index induced unitary matrix representation `inducedUnitaryRep` on `H`
     and `InducedFieldOrbitBridgeData`, deriving `FieldPrimeContext.hInducedOrbit` directly
     from `corollary_2_3_induced_orbit_trace_application` on actual local returns.
3. **Bridge B3 (Theorem 3.4 — Finite-Extension Algebraic Descent):**
   Explicit Frobenius induction `FrobIndSpace` / `frobIndAct` from a normal finite-index
   subgroup `B ⊴ K_D`, subquotient and finite-index Maschke complete reducibility, and
   `FiniteExtensionDescentContext` constructing `Ind_space`, `actInd`, `emb`, `hEmbInj`,
   `hEmbEquiv`, `hIndReductive`, and the descended completely reducible `K_D`- and
   `Γ_D`-actions on `M_space`.
-/

@[expose] public section

open scoped BigOperators Matrix TensorProduct
open MeasureTheory

namespace RMSatoTate.Defs

/-! ### Bridge B1: Proposition 2.1 Ordered-Line Return & Eigenvalue Transport -/

/-- Explicit `2 × 2` diagonal matrix `diag(z₁, z₂)`. -/
def diag2 (z₁ z₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z₁, 0; 0, z₂]

/-- Explicit `2 × 2` anti-diagonal matrix `[[0, w₁], [w₂, 0]]`. -/
def antiDiag2 (w₁ w₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, w₁; w₂, 0]

/-- Quadratic CM field `C` diagonalized on a 2-dimensional plane via its two ordered complex
embeddings `(λ₁, λ₂)`, with Galois action of `G` permuting the ordered embeddings according to
the sign character `ε : G →* ℤˣ` and a separating element `c₀` (`λ₁ c₀ ≠ λ₂ c₀`). -/
structure DiagonalizedCMField (G C : Type*) [Group G] [MulAction G C] where
  ε : G →* ℤˣ
  emb₁ : C → ℂ
  emb₂ : C → ℂ
  c₀ : C
  hSep : emb₁ c₀ ≠ emb₂ c₀
  hAct₁ : ∀ (g : G) (c : C), emb₁ (g • c) = if ε g = 1 then emb₁ c else emb₂ c
  hAct₂ : ∀ (g : G) (c : C), emb₂ (g • c) = if ε g = 1 then emb₂ c else emb₁ c

/-- Diagonal matrix embedding `c ↦ diag(emb₁(c), emb₂(c))` of the CM quadratic field. -/
def DiagonalizedCMField.emb {G C : Type*} [Group G] [MulAction G C]
    (F : DiagonalizedCMField G C) (c : C) : Matrix (Fin 2) (Fin 2) ℂ :=
  diag2 (F.emb₁ c) (F.emb₂ c)

/-- Special-fibre centralizer data for a returning Frobenius endomorphism commuting with the
quadratic CM field `M` over a totally real field `E` of degree `d_E`: faithfulness after
scalar extension `ℂ ⊗[ℚ] C_ret ↪ (Fin d_E → M₂(ℂ))` into Tate planes where every image
commutes with the diagonalized CM generator `diag(z₁ k, z₂ k)` (`z₁ k ≠ z₂ k`). -/
structure SpecialFibreCentralizerData where
  d_E : ℕ
  C_ret : Type
  [instAddC : AddCommGroup C_ret]
  [instModQ : Module ℚ C_ret]
  [instFinQ : FiniteDimensional ℚ C_ret]
  M_sub : Submodule ℚ C_ret
  hMDim : Module.finrank ℚ M_sub = 2 * d_E
  z₁ : Fin d_E → ℂ
  z₂ : Fin d_E → ℂ
  hSep : ∀ k : Fin d_E, z₁ k ≠ z₂ k
  tateRep : (ℂ ⊗[ℚ] C_ret) →ₗ[ℂ] (Fin d_E → Matrix (Fin 2) (Fin 2) ℂ)
  hTateInj : Function.Injective tateRep
  hCommDiag : ∀ (x : ℂ ⊗[ℚ] C_ret) (k : Fin d_E),
    tateRep x k * diag2 (z₁ k) (z₂ k) = diag2 (z₁ k) (z₂ k) * tateRep x k

attribute [instance] SpecialFibreCentralizerData.instAddC
attribute [instance] SpecialFibreCentralizerData.instModQ
attribute [instance] SpecialFibreCentralizerData.instFinQ

/-- Bridge data deriving `CliffordOrbitContext` (`hStepConj` and `hFirstReturnCMAgree`) directly
from:
- **Non-CM side:** invertible measured/Galois step matrices `stepH`/`stepK` around each finite
  coset cycle `(orbitPart o v)` whose first-return products at each cycle representative `y₀`
  are conjugate (for 2D planes, proved from equal determinant, equal trace, and semisimplicity
  by `sl2_conjugate_of_trace_eq_of_semisimple`), yielding one coherent cycle conjugator
  `conjMat` satisfying `hStepConj` at every coset `y`;
- **CM side:** special-fibre centralizer saturation `specCent i : SpecialFibreCentralizerData`
  for a single commuting special-fibre return endomorphism `baseRetEndo o v y i : (specCent i).C_ret`
  (proved to lie in `(specCent i).M_sub` by `proposition_2_1_special_fibre_centralizer_eq`, so
  both marked evaluations `evalH`/`evalK` agree with `(cmDiag i).emb` on the same element of
  `M_sub`) together with `CommutesWithGaloisEndo` coset-lift conjugation transport. -/
structure MarkedCliffordTransportContext (Place : Type) where
  signTorus : SignGroupedTorusContext
  frobLabel : Place → signTorus.GD
  numOrbits : ℕ
  stab : Fin numOrbits → Subgroup signTorus.GD
  [instDecMemStab : ∀ o, DecidablePred (· ∈ stab o)]
  lam : Fin numOrbits → signTorus.X
  hStabSub : ∀ o, (stab o : Set signTorus.GD) ⊆ signTorus.stabilizer (lam o)
  nLift : Fin numOrbits → (Fin signTorus.c → ℤ)
  hNLiftMap : ∀ o, signTorus.q (nLift o) = lam o
  hNLiftSurv : ∀ o i, nLift o i ≠ 0 → ∀ g ∈ signTorus.stabilizer (lam o), signTorus.ε i g = 1
  nonCMDim : Fin numOrbits → ℕ
  /-- Finite cycle partition of `GD ⧸ stab o` under `frobLabel v`. -/
  orbitPart : ∀ (o : Fin numOrbits) (v : Place),
    CosetOrbitPartition signTorus.GD (stab o) (frobLabel v)
  /-- Invertible Galois-side and measured-side step matrices on `GD ⧸ stab o`. -/
  stepKUnit : ∀ (o : Fin numOrbits) (_ : Place),
    (signTorus.GD ⧸ stab o) → (Matrix (Fin (nonCMDim o)) (Fin (nonCMDim o)) ℂ)ˣ
  stepHUnit : ∀ (o : Fin numOrbits) (_ : Place),
    (signTorus.GD ⧸ stab o) → (Matrix (Fin (nonCMDim o)) (Fin (nonCMDim o)) ℂ)ˣ
  /-- Unitarity of the Galois-side step matrices `stepKUnit`. -/
  hStepKUnitary : ∀ (o : Fin numOrbits) (v : Place) (y : signTorus.GD ⧸ stab o),
    (stepKUnit o v y : Matrix (Fin (nonCMDim o)) (Fin (nonCMDim o)) ℂ) *
    (stepKUnit o v y : Matrix (Fin (nonCMDim o)) (Fin (nonCMDim o)) ℂ)ᴴ = 1
  /-- Equality of first-return conjugacy class at each cycle representative `y₀ ∈ (orbitPart o v).reps`
  (discharged on semisimple `2 × 2` planes from equal plane polynomials by
  `sl2_conjugate_of_trace_eq_of_semisimple`). -/
  hFirstReturnConj : ∀ (o : Fin numOrbits) (v : Place),
    ∀ y₀ ∈ (orbitPart o v).reps,
      ∃ C₀ : (Matrix (Fin (nonCMDim o)) (Fin (nonCMDim o)) ℂ)ˣ,
        orbitMatrixProd (fun y => (stepHUnit o v y : Matrix (Fin (nonCMDim o)) (Fin (nonCMDim o)) ℂ))
          (frobLabel v) ((orbitPart o v).resDeg y₀) y₀ =
        (C₀ : Matrix (Fin (nonCMDim o)) (Fin (nonCMDim o)) ℂ) *
        orbitMatrixProd (fun y => (stepKUnit o v y : Matrix (Fin (nonCMDim o)) (Fin (nonCMDim o)) ℂ))
          (frobLabel v) ((orbitPart o v).resDeg y₀) y₀ *
        C₀.inv
  /-- Special-fibre centralizer data on each CM coordinate `i : Fin signTorus.c`, whose
  dimension-saturated subspace `(specCent i).M_sub` is the quadratic CM field. -/
  specCent : Fin signTorus.c → SpecialFibreCentralizerData
  [instCMAct : ∀ i, MulAction signTorus.GD (specCent i).M_sub]
  cmDiag : ∀ i, DiagonalizedCMField signTorus.GD (specCent i).M_sub
  hCMEps : ∀ i, (cmDiag i).ε = signTorus.ε i
  /-- Marked plane evaluations of the special-fibre centralizer `C_ret` on the H- and K-sides,
  both agreeing with `(cmDiag i).emb` on the quadratic CM field `M_sub`. -/
  evalH : ∀ i : Fin signTorus.c, (specCent i).C_ret → Matrix (Fin 2) (Fin 2) ℂ
  evalK : ∀ i : Fin signTorus.c, (specCent i).C_ret → Matrix (Fin 2) (Fin 2) ℂ
  hEvalHOnM : ∀ (i : Fin signTorus.c) (c : (specCent i).M_sub), evalH i c.1 = (cmDiag i).emb c
  hEvalKOnM : ∀ (i : Fin signTorus.c) (c : (specCent i).M_sub), evalK i c.1 = (cmDiag i).emb c
  /-- Step unit scalars on the K-side and H-side. -/
  stepEK : ∀ o, Place → (signTorus.GD ⧸ stab o) → Fin signTorus.c → ℂ
  stepEH : ∀ o, Place → (signTorus.GD ⧸ stab o) → Fin signTorus.c → ℂ
  hStepEKUnit : ∀ o v y i, ‖stepEK o v y i‖ = 1
  hStepEHUnit : ∀ o v y i, ‖stepEH o v y i‖ = 1
  /-- Commuting special-fibre return endomorphism in `(specCent i).C_ret` (NOT pre-assumed to
  lie in `M_sub`; membership in `M_sub` is derived via `proposition_2_1_special_fibre_centralizer_eq`)
  and normalization factor `baseScale`. -/
  baseRetEndo : ∀ o, Place → (signTorus.GD ⧸ stab o) → ∀ i : Fin signTorus.c, (specCent i).C_ret
  baseScale : ∀ o, Place → (signTorus.GD ⧸ stab o) → Fin signTorus.c → ℂ
  /-- Invertible `2 × 2` coset-lift matrices on the H- and K-sides obeying
  `CommutesWithGaloisEndo` for `Quotient.out y`. -/
  cmLiftH : ∀ o, Place → (signTorus.GD ⧸ stab o) → Fin signTorus.c →
    (Matrix (Fin 2) (Fin 2) ℂ)ˣ
  cmLiftK : ∀ o, Place → (signTorus.GD ⧸ stab o) → Fin signTorus.c →
    (Matrix (Fin 2) (Fin 2) ℂ)ˣ
  hCMLiftHComm : ∀ o v y i,
    CommutesWithGaloisEndo (cmDiag i).emb (Quotient.out y) (cmLiftH o v y i : Matrix (Fin 2) (Fin 2) ℂ)
  hCMLiftKComm : ∀ o v y i,
    CommutesWithGaloisEndo (cmDiag i).emb (Quotient.out y) (cmLiftK o v y i : Matrix (Fin 2) (Fin 2) ℂ)
  /-- On any surviving CM coordinate (`∀ g ∈ stabilizer (lam o), ε i g = 1`), the first-return
  orbit scalar products on both sides equal the `(0, 0)` entry of the coset-lift-conjugated
  special-fibre centralizer evaluations `baseScale • evalH baseRetEndo` and
  `baseScale • evalK baseRetEndo`. -/
  hOrbitProdH : ∀ o v y i,
    (∀ g ∈ signTorus.stabilizer (lam o), signTorus.ε i g = 1) →
    orbitScalarProd (fun z => stepEH o v z i) (frobLabel v)
      (Function.minimalPeriod (fun q : signTorus.GD ⧸ stab o => frobLabel v • q) y) y =
    ((cmLiftH o v y i).inv *
      (baseScale o v y i • evalH i (baseRetEndo o v y i)) *
      (cmLiftH o v y i : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
  hOrbitProdK : ∀ o v y i,
    (∀ g ∈ signTorus.stabilizer (lam o), signTorus.ε i g = 1) →
    orbitScalarProd (fun z => stepEK o v z i) (frobLabel v)
      (Function.minimalPeriod (fun q : signTorus.GD ⧸ stab o => frobLabel v • q) y) y =
    ((cmLiftK o v y i).inv *
      (baseScale o v y i • evalK i (baseRetEndo o v y i)) *
      (cmLiftK o v y i : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
  rhoDim : Fin numOrbits → ℕ
  rho : ∀ o, UnitaryMatrixRep (stab o) (rhoDim o)
  isTrivialBType : Fin numOrbits → Prop
  [instDecTriv : DecidablePred isTrivialBType]

attribute [instance] MarkedCliffordTransportContext.instDecMemStab
attribute [instance] MarkedCliffordTransportContext.instCMAct
attribute [instance] MarkedCliffordTransportContext.instDecTriv

/-! ### Bridge B2(a): Theorem 2.2 Distinct-Band Independence -> `hSumOutcomeExpectExpand` -/

/-- Normalized bi-invariant linear Haar expectation on an arbitrary (possibly infinite compact)
group `H`. -/
structure GroupHaarExpectation (H : Type) [Group H] where
  isInt : (H → ℝ) → Prop
  haar : (H → ℝ) → ℝ
  hIntConst : ∀ c : ℝ, isInt (fun _ => c)
  hIntAdd : ∀ f g, isInt f → isInt g → isInt (fun x => f x + g x)
  hIntSmul : ∀ (c : ℝ) f, isInt f → isInt (fun x => c * f x)
  hHaarConst : ∀ c : ℝ, haar (fun _ => c) = c
  hHaarAdd : ∀ f g, isInt f → isInt g → haar (fun x => f x + g x) = haar f + haar g
  hHaarSmul : ∀ (c : ℝ) f, isInt f → haar (fun x => c * f x) = c * haar f
  hLeftInv : ∀ (h : H) (f : H → ℝ), isInt f →
    isInt (fun g => f (h * g)) ∧ haar (fun g => f (h * g)) = haar f
  hRightInv : ∀ (h : H) (f : H → ℝ), isInt f →
    isInt (fun g => f (g * h)) ∧ haar (fun g => f (g * h)) = haar f

/-- Pointwise centered oscillating density perturbation
`ΔP(t, g) = prefixRetainedDensity (bandStart bandLen t) η (entrySignal U r s σ α t g) t - P₀(t)`. -/
noncomputable def deltaPrefixDensity {H : Type*} [Group H] {d : ℕ}
    (U : UnitaryMatrixRep H d) (bandLen eta : ℝ)
    (r s : Fin d) (σ : Bool) (α t : ℝ) (g : H) : ℝ :=
  prefixRetainedDensity (bandStart bandLen t) eta (entrySignal U r s σ α t g) t -
    prefixRetainedDensity (bandStart bandLen t) eta 0 t

/-- Independent-band random profile data on `(probSpace α X).Ω` with bi-invariant Haar
expectation `haarH` on `H`. Supplies ONLY pointwise distinct-band independence
(`⌊t₁/bandLen⌋₊ ≠ ⌊t₂/bandLen⌋₊`), per-band mean `prefixRetainedDensity`, and Fubini
interchange, and DERIVES `ManyIntervalProfileContext.hSumOutcomeExpectExpand` and `hLinZero`
for any arbitrary `frameBase : ℕ → H → H`. -/
structure IndependentBandProfileData where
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
  eta : ℝ
  hEtaPos : 0 < eta
  bandLen : ℝ
  hBandLenPos : 0 < bandLen
  hBandLenLtLog2 : bandLen < Real.log 2
  probSpace : ℝ → ℝ → ExpectationSpace
  haarH : GroupHaarExpectation H
  hIntEntryRe : ∀ r s : Fin d, haarH.isInt (fun g => (U.ρ g r s).re)
  hIntEntryIm : ∀ r s : Fin d, haarH.isInt (fun g => (U.ρ g r s).im)
  /-- Random profile density `P(ω, t, g)` constructed independently on each band
  `k = ⌊t / bandLen⌋₊`. -/
  randDensity : ∀ (α X : ℝ), Fin d → Fin d → Bool → (probSpace α X).Ω → ℝ → H → ℝ
  /-- Per-band expected profile density on the cut interval `[0, X]` equals the prefix-retained
  oscillating density (no requirement for `t > X`, where the cut profile vanishes). -/
  hMeanDensity : ∀ α X r s σ t g, 1 ≤ X → 0 ≤ t → t ≤ X →
    (probSpace α X).expect (fun ω => randDensity α X r s σ ω t g) =
      prefixRetainedDensity (bandStart bandLen t) eta (entrySignal U r s σ α t g) t
  /-- Pointwise independence across distinct bands `⌊t₁ / bandLen⌋₊ ≠ ⌊t₂ / bandLen⌋₊` on
  the cut interval `[0, X]`. -/
  hDistinctBandIndep : ∀ α X r s σ t₁ t₂ g₁ g₂, 1 ≤ X →
    0 ≤ t₁ → t₁ ≤ X → 0 ≤ t₂ → t₂ ≤ X →
    ⌊t₁ / bandLen⌋₊ ≠ ⌊t₂ / bandLen⌋₊ →
    (probSpace α X).expect (fun ω =>
      randDensity α X r s σ ω t₁ g₁ * randDensity α X r s σ ω t₂ g₂) =
    (probSpace α X).expect (fun ω => randDensity α X r s σ ω t₁ g₁) *
      (probSpace α X).expect (fun ω => randDensity α X r s σ ω t₂ g₂)
  /-- Haar integrability of shifted matrix-entry products `(U g)_{rs} · (U (g h))_{rs}`. -/
  hIntEntryProdReRe : ∀ (r s : Fin d) (h : H),
    haarH.isInt (fun g => (U.ρ g r s).re * (U.ρ (g * h) r s).re)
  hIntEntryProdReIm : ∀ (r s : Fin d) (h : H),
    haarH.isInt (fun g => (U.ρ g r s).re * (U.ρ (g * h) r s).im)
  hIntEntryProdImRe : ∀ (r s : Fin d) (h : H),
    haarH.isInt (fun g => (U.ρ g r s).im * (U.ρ (g * h) r s).re)
  hIntEntryProdImIm : ∀ (r s : Fin d) (h : H),
    haarH.isInt (fun g => (U.ρ g r s).im * (U.ρ (g * h) r s).im)
  /-- Fubini interchange for the per-outcome lag-correlation functional `outcomeR` with the
  expectation `probSpace α X` (bringing `expect` inside the finite `(p, j, h)` sum, time
  integral `0..(X - l)`, and `haarH`). -/
  outcomeR : ∀ α X, Fin d → Fin d → Bool → (probSpace α X).Ω → ℝ
  hExpectOutcomeFubini : ∀ α X r s σ, 1 ≤ X →
    (probSpace α X).expect (outcomeR α X r s σ) =
      ∑ p ∈ retainedPrimesLe isRetainedPrime ⌊Real.exp X⌋₊,
        ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
          if (j : ℝ) * Real.log (p : ℝ) < X then
            Real.log (p : ℝ) *
              ∑ h ∈ supp p, prob p h *
                ∫ t in (0 : ℝ)..(X - (j : ℝ) * Real.log (p : ℝ)),
                  Real.exp t *
                    haarH.haar (fun g =>
                      (probSpace α X).expect (fun ω =>
                        randDensity α X r s σ ω t g *
                          randDensity α X r s σ ω (t + (j : ℝ) * Real.log (p : ℝ)) (g * h ^ j)))
          else 0

attribute [instance] IndependentBandProfileData.instDecRetained
attribute [instance] IndependentBandProfileData.instGroupH

/-- Canonical baseline scalar lag-correlation `baseR0 X` computed from `P₀(t) = e^{-t/2}`. -/
noncomputable def IndependentBandProfileData.baseR0 (I : IndependentBandProfileData) (X : ℝ) : ℝ :=
  ∑ p ∈ retainedPrimesLe I.isRetainedPrime ⌊Real.exp X⌋₊,
    ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
      if (j : ℝ) * Real.log (p : ℝ) < X then
        Real.log (p : ℝ) *
          ∑ h ∈ I.supp p, I.prob p h *
            ∫ t in (0 : ℝ)..(X - (j : ℝ) * Real.log (p : ℝ)),
              Real.exp t *
                prefixRetainedDensity (bandStart I.bandLen t) I.eta 0 t *
                prefixRetainedDensity (bandStart I.bandLen (t + (j : ℝ) * Real.log (p : ℝ)))
                  I.eta 0 (t + (j : ℝ) * Real.log (p : ℝ))
      else 0

/-! ### Bridge B2(b): Actual Induced Unitary Rep `Ind_{H_D}^H W` & `FieldPrimeContext.hInducedOrbit` -/

/-- Explicit induced unitary matrix entry for `Ind_{H_D}^H W` on `Fin k × Fin d ≃ Fin (k * d)`. -/
noncomputable def inducedBlockMatrix {H : Type*} [Group H]
    (H_D : Subgroup H) [DecidablePred (· ∈ H_D)] {k d : ℕ}
    (e : Fin k ≃ (H ⧸ H_D)) (W : UnitaryMatrixRep H_D d) (g : H) :
    Matrix (Fin (k * d)) (Fin (k * d)) ℂ :=
  fun a b =>
    let ia := (finProdFinEquiv.symm a).1
    let ra := (finProdFinEquiv.symm a).2
    let ib := (finProdFinEquiv.symm b).1
    let rb := (finProdFinEquiv.symm b).2
    if h : (Quotient.out (e ia))⁻¹ * g * Quotient.out (e ib) ∈ H_D then
      W.ρ ⟨(Quotient.out (e ia))⁻¹ * g * Quotient.out (e ib), h⟩ ra rb
    else 0

/-- Local orbit-bijection bridge data linking actual local prime distributions `(supp, prob)`
on `H` and finite-index `H_D ≤ H` to `FieldPrimeContext.hInducedOrbit`. -/
structure InducedFieldOrbitBridgeData where
  isRetainedPrime : ℕ → Prop
  [instDecRetained : DecidablePred isRetainedPrime]
  H : Type
  [instGroupH : Group H]
  H_D : Subgroup H
  [instFinQuot : Finite (H ⧸ H_D)]
  [instDecMem : DecidablePred (· ∈ H_D)]
  idx : ℕ
  cosetEquiv : Fin idx ≃ (H ⧸ H_D)
  d : ℕ
  W : UnitaryMatrixRep H_D d
  hWNoInv : W.fixedSubspace = ⊥
  supp : ℕ → Finset H
  prob : ℕ → H → ℝ
  Place : Type
  [instDecEqPlace : DecidableEq Place]
  ratPrime : Place → ℕ
  resDeg : Place → ℕ
  placesAbove : ℕ → Finset Place
  hPlacesRatPrime : ∀ p, ∀ v ∈ placesAbove p, ratPrime v = p
  /-- Orbit partition of `H ⧸ H_D` under `h ∈ supp p`. -/
  orbitPart : ℕ → ∀ h : H, CosetOrbitPartition H H_D h
  /-- For each retained prime `p` and each `h ∈ supp p`, places above `p` biject with the
  coset orbits `(orbitPart p h).reps` with matching residue degrees. -/
  placeToRep : ℕ → H → Place → (H ⧸ H_D)
  hPlaceToRepMem : ∀ p, Nat.Prime p → isRetainedPrime p → ∀ h ∈ supp p,
    ∀ v ∈ placesAbove p, placeToRep p h v ∈ (orbitPart p h).reps
  hPlaceToRepInj : ∀ p, Nat.Prime p → isRetainedPrime p → ∀ h ∈ supp p,
    Set.InjOn (placeToRep p h) (placesAbove p : Set Place)
  hPlaceToRepSurj : ∀ p, Nat.Prime p → isRetainedPrime p → ∀ h ∈ supp p,
    ∀ y ∈ (orbitPart p h).reps, ∃ v ∈ placesAbove p, placeToRep p h v = y
  hResDegMatch : ∀ p, Nat.Prime p → isRetainedPrime p → ∀ h ∈ supp p,
    ∀ v ∈ placesAbove p, resDeg v = (orbitPart p h).resDeg (placeToRep p h v)

attribute [instance] InducedFieldOrbitBridgeData.instDecRetained
attribute [instance] InducedFieldOrbitBridgeData.instGroupH
attribute [instance] InducedFieldOrbitBridgeData.instFinQuot
attribute [instance] InducedFieldOrbitBridgeData.instDecMem
attribute [instance] InducedFieldOrbitBridgeData.instDecEqPlace

/-- Actual expected local return trace `bD v j = E_p[tr W(h_v^j)]` at place `v` above `p`. -/
noncomputable def InducedFieldOrbitBridgeData.bD (D : InducedFieldOrbitBridgeData)
    (v : D.Place) (j : ℕ) : ℂ :=
  ∑ h ∈ D.supp (D.ratPrime v),
    (D.prob (D.ratPrime v) h : ℂ) *
      Matrix.trace (D.W.ρ ((D.orbitPart (D.ratPrime v) h).frobReturn
        (D.placeToRep (D.ratPrime v) h v) ^ j))

/-! ### Bridge B3: Theorem 3.4 Finite-Extension Algebraic Descent -/

/-- Frobenius-induced `ℂ`-vector space `Ind_B^{K_D}(M)` of `B`-equivariant functions
`f : K_D → M` satisfying `f (k * b) = actB b⁻¹ (f k)`. -/
def FrobIndSpace {K_D M : Type*} [Group K_D] [AddCommGroup M] [Module ℂ M]
    (B : Subgroup K_D) (actB : B → (M →ₗ[ℂ] M)) : Submodule ℂ (K_D → M) where
  carrier := {f : K_D → M | ∀ (k : K_D) (b : B), f (k * (b : K_D)) = actB b⁻¹ (f k)}
  add_mem' ha hb k b := by simp [Pi.add_apply, ha k b, hb k b]
  zero_mem' k b := by simp
  smul_mem' r _ ha k b := by simp [Pi.smul_apply, ha k b]

/-- Left-regular `K_D`-action `(actInd k₀ f)(k) = f(k₀⁻¹ * k)` on `FrobIndSpace B actB`. -/
def frobIndAct {K_D M : Type*} [Group K_D] [AddCommGroup M] [Module ℂ M]
    (B : Subgroup K_D) (actB : B → (M →ₗ[ℂ] M)) (k₀ : K_D) :
    FrobIndSpace B actB →ₗ[ℂ] FrobIndSpace B actB where
  toFun f :=
    ⟨fun k => f.1 (k₀⁻¹ * k), fun k b => by
      have h := f.2 (k₀⁻¹ * k) b
      simpa [mul_assoc] using h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite-extension algebraic descent context (Theorem 3.4 proof):
in the Theorem 3.4 application, `Γ_D` is the normalized double cover `Γ̃_D`, `Γ_L := B.comap ι`
is its finite-index subgroup `Γ̃_L`, and `M_space` is the normalized dual `M^n`.
Given a representation `(M_space, actΓD)` of `Γ_D` whose restriction to `Γ_L` (for a normal
finite-index subgroup `B ⊴ K_D` with coinciding coset spaces `K_D = ι(Γ_D) · B`) is realized
as a subquotient `U_sub / W_sub` of a completely reducible `B`-representation `(T_space, actT)`,
together with matrix-coefficient Zariski density of `ι(Γ_D)` in `K_D` on `Ind_B^{K_D}(M)`,
constructs `Ind_space`, `actInd`, `emb`, `actKD`, and proves `IsCompletelyReducible` for
`actInd`, `actKD`, and `actΓD`. -/
structure FiniteExtensionDescentContext where
  Γ_D : Type
  [instGroupΓD : Group Γ_D]
  K_D : Type
  [instGroupKD : Group K_D]
  B : Subgroup K_D
  [instNormalB : B.Normal]
  [instFinQuot : Finite (K_D ⧸ B)]
  ι : Γ_D →* K_D
  /-- Coinciding coset spaces `Γ_D / Γ_L ≃ K_D / B`, i.e., `K_D = ι(Γ_D) · B`. -/
  hCosetSurj : ∀ k : K_D, ∃ (g : Γ_D) (b : B), k = ι g * (b : K_D)
  M_space : Type
  [instAddM : AddCommGroup M_space]
  [instModM : Module ℂ M_space]
  actΓD : Γ_D → (M_space →ₗ[ℂ] M_space)
  hActΓDOne : ∀ x, actΓD 1 x = x
  hActΓDMul : ∀ g₁ g₂ x, actΓD (g₁ * g₂) x = actΓD g₁ (actΓD g₂ x)
  /-- Completely reducible algebraic `B`-representation realizing `Res_{Γ_L} M` as a
  subquotient `U_sub / W_sub`. -/
  T_space : Type
  [instAddT : AddCommGroup T_space]
  [instModT : Module ℂ T_space]
  actT : B → (T_space →ₗ[ℂ] T_space)
  hActTOne : ∀ t, actT 1 t = t
  hActTMul : ∀ b₁ b₂ t, actT (b₁ * b₂) t = actT b₁ (actT b₂ t)
  hReductiveT : IsCompletelyReducible actT
  U_sub : Submodule ℂ T_space
  W_sub : Submodule ℂ T_space
  hWLeU : W_sub ≤ U_sub
  hUInv : ∀ b : B, U_sub.map (actT b) ≤ U_sub
  hWInv : ∀ b : B, W_sub.map (actT b) ≤ W_sub
  /-- Linear isomorphism between `M_space` and the `B`-subquotient `U_sub ⧸ W_sub.comap U_sub.subtype`. -/
  isoSubquot : M_space ≃ₗ[ℂ] (U_sub ⧸ W_sub.comap U_sub.subtype)
  /-- Compatibility of `actΓD` on `Γ_L = B.comap ι` with the `B`-subquotient action. -/
  hResCompat : ∀ (g : Γ_D) (hg : ι g ∈ B) (x : M_space),
    isoSubquot (actΓD g x) =
      Submodule.mapQ (W_sub.comap U_sub.subtype) (W_sub.comap U_sub.subtype)
        ((actT ⟨ι g, hg⟩).restrict (fun _ hu => hUInv ⟨ι g, hg⟩ ⟨_, hu, rfl⟩))
        (fun u hu => by
          change actT ⟨ι g, hg⟩ u.1 ∈ W_sub
          exact hWInv ⟨ι g, hg⟩ ⟨u.1, hu, rfl⟩)
        (isoSubquot x)

attribute [instance] FiniteExtensionDescentContext.instGroupΓD
attribute [instance] FiniteExtensionDescentContext.instGroupKD
attribute [instance] FiniteExtensionDescentContext.instNormalB
attribute [instance] FiniteExtensionDescentContext.instFinQuot
attribute [instance] FiniteExtensionDescentContext.instAddM
attribute [instance] FiniteExtensionDescentContext.instModM
attribute [instance] FiniteExtensionDescentContext.instAddT
attribute [instance] FiniteExtensionDescentContext.instModT

/-- Induced `B`-action on `D.M_space` transported from the subquotient `U_sub / W_sub` via
`D.isoSubquot`. -/
def FiniteExtensionDescentContext.actB (D : FiniteExtensionDescentContext) (b : D.B) :
    D.M_space →ₗ[ℂ] D.M_space :=
  D.isoSubquot.symm.toLinearMap.comp <|
    (Submodule.mapQ (D.W_sub.comap D.U_sub.subtype) (D.W_sub.comap D.U_sub.subtype)
      ((D.actT b).restrict (fun _ hu => D.hUInv b ⟨_, hu, rfl⟩))
      (fun u hu => by
        change D.actT b u.1 ∈ D.W_sub
        exact D.hWInv b ⟨u.1, hu, rfl⟩)).comp D.isoSubquot.toLinearMap

end RMSatoTate.Defs
