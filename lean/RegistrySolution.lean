-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.UniformConvergence
import RMSatoTate.Paper.Statements

/-!
# Palomar Solution: Six Core Deductions (Seven Declarations) for RM Abelian Varieties

Solution module proving the seven compared declarations of `RegistryChallenge.lean` covering all
six core outcomes of Dave Goel, *Generalized Riemann Hypothesis Proven for Abelian Varieties with
Real Multiplication over Totally Real and CM Fields* (v2):
1. `theorem_2_2_prime_estimates` (Theorem 2.2)
2. `corollary_2_3_field_estimates` (Corollary 2.3)
3. `theorem_3_4_pure_tensor_comparison` (Theorem 3.4: comparison and meromorphic-germ continuation)
4. `theorem_3_4_global_clifford_representation_application` (Theorem 3.4: global unitary `H_D`-action)
5. `theorem_3_5_all_rep_sato_tate_application` (Theorem 3.5)
6. `theorem_3_6_strong_tate` (Theorem 3.6)
7. `theorem_4_1_brauer_complement_transfer_application` (Theorem 4.1: common-field completion)

Public imports match the targeted Mathlib imports of `RegistryChallenge.lean`; the companion
library `RMSatoTate.Paper.Statements` is imported privately (`import RMSatoTate.Paper.Statements`)
so no companion typeclass instances affect public elaboration. Together, `RegistrySolution.lean`
and the companion `RMSatoTate` library derive every compared theorem from its explicit typed
hypotheses using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
Constructing arithmetic abelian varieties and verifying cited external theorems remain outside
Lean.
-/

@[expose] public section

open scoped BigOperators Matrix
open Filter MeasureTheory

namespace RMSatoTateRegistry

/-! ### 1. Arithmetic Scope Metadata and Analytic Predicates -/

/-- Signature class of a number field (`totallyReal`, `cm`, or `mixedSignature`). -/
inductive FieldSignature where
  | totallyReal | cm | mixedSignature
  deriving DecidableEq, Repr

/-- Predicate that a number field is totally real or CM. -/
def IsTotallyRealOrCM (s : FieldSignature) : Prop := s = .totallyReal ∨ s = .cm

/-- Metadata record for an abelian variety `A / F` with self-adjoint real multiplication by `E`
(supplied dimension, centralizer dimension, and `geomEndEqRealField` predicate; arithmetic
realization is external). -/
structure RealMultiplicationFactor where
  (dim centralizerDimOverE : ℕ)
  hDimPos : 1 ≤ dim
  geomEndEqRealField : Prop
  hGeomEndDim : geomEndEqRealField → centralizerDimOverE = 1

/-- Section 3 scope metadata: natural-number field IDs and signatures (arithmetic fields external). -/
structure MarkedFamilyScope where
  (baseFieldId extFieldId : ℕ)
  (baseSignature extSignature : FieldSignature)
  hBase : IsTotallyRealOrCM baseSignature
  factors : List RealMultiplicationFactor

/-- Section 4 scope metadata: natural-number field IDs, signature tags, exponents `(m, n)`, and
optional factor predicates (extension, Galois, and Artin-action laws are external). -/
structure CompletedPairScope where
  (baseFieldId twistFieldId m n : ℕ)
  (baseSignature twistSignature : FieldSignature)
  hBase : IsTotallyRealOrCM baseSignature
  hTwist : IsTotallyRealOrCM twistSignature
  (factor₁ factor₂ : Option RealMultiplicationFactor)
  hFactor₁ : 0 < m → ∃ A₁, factor₁ = some A₁ ∧ A₁.geomEndEqRealField
  hFactor₂ : 0 < n → ∃ A₂, factor₂ = some A₂ ∧ A₂.geomEndEqRealField

/-- Arithmetic weight `w = m + n` of `Sym^m R_1 ⊗ Sym^n R_2 ⊗ τ`. -/
def CompletedPairScope.weight (S : CompletedPairScope) : ℕ := S.m + S.n
/-- Open right half-plane `{u ∈ ℂ | σ < Re u}`. -/
def HalfPlaneGt (σ : ℝ) : Set ℂ := {u : ℂ | σ < u.re}
/-- Holomorphic and nowhere vanishing on `U ⊆ ℂ`. -/
def HolomorphicUnitOn (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ ∀ u ∈ U, f u ≠ 0
/-- Complete reducibility of a linear group action on a `ℂ`-vector space. -/
def IsCompletelyReducible {G V : Type*} [AddCommGroup V] [Module ℂ V] (act : G → (V →ₗ[ℂ] V)) : Prop :=
  ∀ W : Submodule ℂ V, (∀ g : G, W.map (act g) ≤ W) →
    ∃ W' : Submodule ℂ V, (∀ g : G, W'.map (act g) ≤ W') ∧ IsCompl W W'
/-- Subspace of vectors fixed by a linear group action `act`. -/
def linearFixedSubspace {G V : Type*} [AddCommGroup V] [Module ℂ V] (act : G → (V →ₗ[ℂ] V)) : Submodule ℂ V where
  carrier := {x : V | ∀ g : G, act g x = x}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero (act g)
  smul_mem' r _ ha g := by rw [map_smul, ha g]

/-! ### 2. Unitary Representations, Prime Estimates (Thm. 2.2), and Field Sums (Cor. 2.3) -/

/-- Conjugated Frobenius return element `tx⁻¹ * h_p ^ f_v * tx`. -/
def returnElem {H : Type*} [Group H] (tx h_p : H) (f_v : ℕ) : H := tx⁻¹ * h_p ^ f_v * tx

/-- Submodular nonnegative cost functional on a distributive lattice with bottom. -/
structure SubmodularCost (α : Type*) [DistribLattice α] [OrderBot α] where
  cost : α → ℝ
  hNonneg : ∀ x, 0 ≤ cost x
  hBot : cost ⊥ = 0
  hSubmod : ∀ x y, cost (x ⊓ y) + cost (x ⊔ y) ≤ cost x + cost y

/-- Finite-dimensional unitary matrix representation `ρ : H → U(d)`. -/
structure UnitaryMatrixRep (H : Type*) [Group H] (d : ℕ) where
  ρ : H →* Matrix (Fin d) (Fin d) ℂ
  hUnitary : ∀ g : H, ρ g * (ρ g)ᴴ = 1

/-- Subspace of vectors in `ℂ^d` fixed by a unitary representation `U`. -/
def UnitaryMatrixRep.fixedSubspace {H : Type*} [Group H] {d : ℕ} (U : UnitaryMatrixRep H d) :
    Submodule ℂ (Fin d → ℂ) where
  carrier := {v : Fin d → ℂ | ∀ g : H, U.ρ g *ᵥ v = v}
  add_mem' ha hb g := by rw [Matrix.mulVec_add, ha g, hb g]
  zero_mem' g := Matrix.mulVec_zero _
  smul_mem' r _ ha g := by rw [Matrix.mulVec_smul, ha g]
/-- Fixed subspace of the representation induced from `Δ ≤ G` to `G`. -/
def UnitaryMatrixRep.inducedFixedSubspace {G : Type*} [Group G] (Δ : Subgroup G) {d : ℕ}
    (U : UnitaryMatrixRep Δ d) : Submodule ℂ (G → (Fin d → ℂ)) where
  carrier := {f | (∀ (x : G) (s : Δ), f (x * (s : G)) = U.ρ s⁻¹ *ᵥ f x) ∧ (∀ (g x : G), f (g * x) = f x)}
  add_mem' ha hb := ⟨fun x s => by rw [Pi.add_apply, Pi.add_apply, ha.1 x s, hb.1 x s, Matrix.mulVec_add],
    fun g x => by rw [Pi.add_apply, Pi.add_apply, ha.2 g x, hb.2 g x]⟩
  zero_mem' := ⟨fun _ _ => by rw [Pi.zero_apply, Pi.zero_apply, Matrix.mulVec_zero], fun _ _ => rfl⟩
  smul_mem' r _ ha := ⟨fun x s => by rw [Pi.smul_apply, Pi.smul_apply, ha.1 x s, Matrix.mulVec_smul],
    fun g x => by rw [Pi.smul_apply, Pi.smul_apply, ha.2 g x]⟩
/-- Orthogonal complement of `W.fixedSubspace` in `ℂ^d` under `dotProduct (star u) v`. -/
def UnitaryMatrixRep.fixedOrthComplement {H : Type*} [Group H] {d : ℕ} (W : UnitaryMatrixRep H d) :
    Submodule ℂ (Fin d → ℂ) where
  carrier := {v : Fin d → ℂ | ∀ u ∈ W.fixedSubspace, dotProduct (star u) v = 0}
  add_mem' ha hb u hu := by rw [dotProduct_add, ha u hu, hb u hu, add_zero]
  zero_mem' u _ := dotProduct_zero (star u)
  smul_mem' r _ ha u hu := by rw [dotProduct_smul, ha u hu, smul_zero]
/-- Invariance of `W.fixedOrthComplement` under the unitary action `W.ρ g`. -/
lemma UnitaryMatrixRep.fixedOrthComplement_invariant {H : Type*} [Group H] {d : ℕ}
    (W : UnitaryMatrixRep H d) (g : H) {v : Fin d → ℂ} (hv : v ∈ W.fixedOrthComplement) :
    W.ρ g *ᵥ v ∈ W.fixedOrthComplement := by
  intro u hu
  have hLeft : (W.ρ g)ᴴ * W.ρ g = 1 := by
    have hAdj : (W.ρ g)ᴴ = W.ρ g⁻¹ := by
      calc (W.ρ g)ᴴ = (W.ρ g⁻¹ * W.ρ g) * (W.ρ g)ᴴ := by rw [← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
        _ = W.ρ g⁻¹ := by rw [Matrix.mul_assoc, W.hUnitary g, Matrix.mul_one]
    rw [hAdj, ← map_mul, inv_mul_cancel, map_one]
  have hAdj : dotProduct (star (W.ρ g *ᵥ u)) (W.ρ g *ᵥ v) = dotProduct (star u) (((W.ρ g)ᴴ * W.ρ g) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    calc ∑ x, ∑ j, ∑ i, star (W.ρ g x i) * star (u i) * (W.ρ g x j * v j) = ∑ x, ∑ i, ∑ j, star (W.ρ g x i) * star (u i) * (W.ρ g x j * v j) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ x, ∑ j, star (W.ρ g x i) * star (u i) * (W.ρ g x j * v j) := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ x, star (u i) * (star (W.ρ g x i) * W.ρ g x j * v j) := Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by rw [mul_comm (star (W.ρ g x i)), mul_assoc, mul_assoc]
  rw [← hu g, hAdj, hLeft, Matrix.one_mulVec]; exact hv u hu
/-- Restricted linear action of `W.ρ g` on `W.fixedOrthComplement`. -/
def UnitaryMatrixRep.fixedOrthMap {H : Type*} [Group H] {d : ℕ} (W : UnitaryMatrixRep H d) (g : H) :
    W.fixedOrthComplement →ₗ[ℂ] W.fixedOrthComplement where
  toFun v := ⟨W.ρ g *ᵥ v.1, W.fixedOrthComplement_invariant g v.2⟩
  map_add' u v := Subtype.ext (Matrix.mulVec_add (W.ρ g) u.1 v.1)
  map_smul' r v := Subtype.ext (Matrix.mulVec_smul (W.ρ g) r v.1)

/-- Retained rational primes `p ≤ N`. -/
def retainedPrimesLe (isRetained : ℕ → Prop) [DecidablePred isRetained] (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ isRetained p)
/-- Finite real-weighted sum of power traces. Under `hProbNonneg` and `hProbSum` it is an expectation. -/
def expectedFrobTrace {H : Type} [Group H] {d : ℕ} (U : UnitaryMatrixRep H d)
    (supp : ℕ → Finset H) (prob : ℕ → H → ℝ) (p j : ℕ) : ℂ :=
  ∑ h ∈ supp p, (prob p h : ℂ) * Matrix.trace (U.ρ (h ^ j))
/-- Fejér-weighted prime-power ramp `P_U(α, X)` on retained rational primes. -/
noncomputable def canonicalFejerRamp (isRetained : ℕ → Prop) [DecidablePred isRetained]
    (b : ℕ → ℕ → ℂ) (α X : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe isRetained ⌊Real.exp X⌋₊, ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
    if (j : ℝ) * Real.log (p : ℝ) < X then
      (((X - (j : ℝ) * Real.log (p : ℝ)) * Real.log (p : ℝ) : ℝ) : ℂ) * b p j *
        Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (((j : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)) else 0
/-- Weighted prime-power sum `∑_{p^j ≤ x} (log p) b(p, j)`. -/
noncomputable def canonicalPrimePowSum (isRetained : ℕ → Prop) [DecidablePred isRetained]
    (b : ℕ → ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe isRetained ⌊x⌋₊, ∑ j ∈ Finset.Icc 1 (⌊Real.log x / Real.log 2⌋₊ + 1),
    if (p : ℝ) ^ j ≤ x then ((Real.log (p : ℝ) : ℝ) : ℂ) * b p j else 0
/-- Weighted prime sum `∑_{p ≤ x} (log p) b(p, 1)`. -/
noncomputable def canonicalPrimeLogSum (isRetained : ℕ → Prop) [DecidablePred isRetained]
    (b : ℕ → ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe isRetained ⌊x⌋₊, ((Real.log (p : ℝ) : ℝ) : ℂ) * b p 1
/-- Higher prime-power sum `∑_{p^j ≤ x, j ≥ 2} (log p) b(p, j)`. -/
noncomputable def canonicalHigherPowSum (isRetained : ℕ → Prop) [DecidablePred isRetained]
    (b : ℕ → ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe isRetained ⌊x⌋₊, ∑ j ∈ Finset.Icc 2 (⌊Real.log x / Real.log 2⌋₊ + 1),
    if (p : ℝ) ^ j ≤ x then ((Real.log (p : ℝ) : ℝ) : ℂ) * b p j else 0
/-- Unweighted prime sum `∑_{p ≤ x} b(p, 1)`. -/
noncomputable def canonicalPrimeSum (isRetained : ℕ → Prop) [DecidablePred isRetained]
    (b : ℕ → ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe isRetained ⌊x⌋₊, b p 1
/-- Partial logarithmic Euler sum `∑_{p ≤ N} ∑_{1 ≤ j ≤ N} b(p, j) p^{-js} / j`. -/
noncomputable def canonicalLogEulerPartial (isRetained : ℕ → Prop) [DecidablePred isRetained]
    (b : ℕ → ℕ → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ retainedPrimesLe isRetained N, ∑ j ∈ Finset.Icc 1 N, b p j * ((p : ℂ) ^ (-((j : ℂ) * s))) / (j : ℂ)

/-- Inputs for Theorem 2.2 on a unitary representation `U` with `U^H = 0` and local laws. -/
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
  (eps C_scalar C_cost : ℝ)
  hEpsPos : 0 < eps
  hScalarNonneg : 0 ≤ C_scalar
  hCostNonneg : 0 ≤ C_cost
  Profile : Type
  [instDistLat : DistribLattice Profile]
  [instOrderBot : OrderBot Profile]
  submod : SubmodularCost Profile
  numSlots : ℝ → ℝ → ℕ
  profileP : ℝ → ℝ → Profile
  slotJ : ∀ α X, Fin (numSlots α X) → Profile
  hSlotDisj : ∀ α X, Pairwise (fun i j => slotJ α X i ⊓ slotJ α X j = ⊥)
  (profileR profileMassMoment profileR0 profileLin : ℝ → ℝ → ℝ)
  hAreaIneq : ∀ α X, 1 ≤ X → profileR α X ≤ profileMassMoment α X +
    ∑ k : Fin (numSlots α X), submod.cost (profileP α X ⊓ slotJ α X k)
  hQuadExpand : ∀ α X, 1 ≤ X → profileR α X = profileR0 α X + 2 * eps * profileLin α X +
    eps ^ 2 * (canonicalFejerRamp isRetainedPrime (expectedFrobTrace U supp prob) α X).re
  hLinZero : U.fixedSubspace = ⊥ → ∀ α X, 1 ≤ X → profileLin α X = 0
  hScalarRect : ∀ α X, 1 ≤ X → profileMassMoment α X - profileR0 α X ≤ C_scalar * X
  hProfilePlusSlotsCost : ∀ α X, 1 ≤ X →
    submod.cost (profileP α X) + ∑ k : Fin (numSlots α X), submod.cost (slotJ α X k) ≤ C_cost * X * Real.log (2 + |α|)
  hFourierExtract : (∃ C_U : ℝ, 0 ≤ C_U ∧ ∀ α X : ℝ, 1 ≤ X →
      (canonicalFejerRamp isRetainedPrime (expectedFrobTrace U supp prob) α X).re ≤ C_U * X * Real.log (2 + |α|)) →
    canonicalPrimePowSum isRetainedPrime (expectedFrobTrace U supp prob) =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2)
  hChebyshevHigher : canonicalHigherPowSum isRetainedPrime (expectedFrobTrace U supp prob) =O[atTop] (fun x : ℝ => Real.sqrt x)
  logEulerLimit : ℂ → ℂ
  hPartialSummation :
    canonicalPrimeLogSum isRetainedPrime (expectedFrobTrace U supp prob) =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) →
    canonicalPrimeSum isRetainedPrime (expectedFrobTrace U supp prob) =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) ∧
    (∀ K : Set ℂ, K ⊆ HalfPlaneGt ((1 : ℝ) / 2) → IsCompact K →
      TendstoUniformlyOn (canonicalLogEulerPartial isRetainedPrime (expectedFrobTrace U supp prob)) logEulerLimit atTop K) ∧
    DifferentiableOn ℂ logEulerLimit (HalfPlaneGt ((1 : ℝ) / 2))

attribute [instance] PrimeEstimateContext.instDecRetained PrimeEstimateContext.instGroupH PrimeEstimateContext.instDistLat PrimeEstimateContext.instOrderBot

/-- Expected Frobenius trace `b(p, j)` attached to `E`. -/
def PrimeEstimateContext.b (E : PrimeEstimateContext) (p j : ℕ) : ℂ := expectedFrobTrace E.U E.supp E.prob p j
/-- Fejér ramp `P_U(α, X)` attached to `E`. -/
noncomputable def PrimeEstimateContext.fejerRamp (E : PrimeEstimateContext) (α X : ℝ) : ℂ := canonicalFejerRamp E.isRetainedPrime E.b α X
/-- Weighted prime-power sum attached to `E`. -/
noncomputable def PrimeEstimateContext.primePowSum (E : PrimeEstimateContext) (x : ℝ) : ℂ := canonicalPrimePowSum E.isRetainedPrime E.b x
/-- Unweighted prime sum attached to `E`. -/
noncomputable def PrimeEstimateContext.primeSum (E : PrimeEstimateContext) (x : ℝ) : ℂ := canonicalPrimeSum E.isRetainedPrime E.b x
/-- Partial logarithmic Euler sum attached to `E`. -/
noncomputable def PrimeEstimateContext.logEulerPartial (E : PrimeEstimateContext) (N : ℕ) (s : ℂ) : ℂ := canonicalLogEulerPartial E.isRetainedPrime E.b N s

/-- Inputs for Corollary 2.3: place traces satisfying the numerical orbit identity `hInducedOrbit` (induced-representation origin is external). -/
structure FieldPrimeContext where
  degD : ℕ
  hDegPos : 1 ≤ degD
  induced : PrimeEstimateContext
  Place : Type
  [instDecEqPlace : DecidableEq Place]
  (ratPrime resDeg : Place → ℕ)
  hResDegPos : ∀ v : Place, 1 ≤ resDeg v
  placesAbove : ℕ → Finset Place
  hPlacesRatPrime : ∀ p, ∀ v ∈ placesAbove p, ratPrime v = p
  hPlacesCard : ∀ p, (placesAbove p).card ≤ degD
  bD : Place → ℕ → ℂ
  traceBound : ℝ
  hTraceBoundNonneg : 0 ≤ traceBound
  hTraceBound : ∀ v j, ‖bD v j‖ ≤ traceBound
  hInducedOrbit : ∀ p, Nat.Prime p → induced.isRetainedPrime p → ∀ m, 1 ≤ m →
    induced.b p m = ∑ v ∈ placesAbove p, if resDeg v ∣ m then (resDeg v : ℂ) * bD v (m / resDeg v) else 0
  hPlaceHigherBound :
    (fun x : ℝ => ∑ p ∈ retainedPrimesLe induced.isRetainedPrime ⌊x⌋₊, ∑ v ∈ placesAbove p,
      ∑ j ∈ Finset.Icc 2 (⌊Real.log x / Real.log 2⌋₊ + 1),
        if ((p ^ resDeg v : ℕ) : ℝ) ^ j ≤ x then ((Real.log ((p ^ resDeg v : ℕ) : ℝ) : ℝ) : ℂ) * bD v j else 0)
      =O[atTop] (fun x : ℝ => (degD : ℝ) * Real.sqrt x)
  hPlacePartialSum :
    (fun x : ℝ => ∑ p ∈ retainedPrimesLe induced.isRetainedPrime ⌊x⌋₊, ∑ v ∈ placesAbove p,
      if ((p ^ resDeg v : ℕ) : ℝ) ≤ x then ((Real.log ((p ^ resDeg v : ℕ) : ℝ) : ℝ) : ℂ) * bD v 1 else 0)
      =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) →
    (fun x : ℝ => ∑ p ∈ retainedPrimesLe induced.isRetainedPrime ⌊x⌋₊, ∑ v ∈ placesAbove p,
      if ((p ^ resDeg v : ℕ) : ℝ) ≤ x then bD v 1 else 0) =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x))
  deletedLogLimit : Finset Place → ℂ → ℂ
  hDeletedLogLimit : ∀ S' : Finset Place,
    (∀ K : Set ℂ, K ⊆ HalfPlaneGt ((1 : ℝ) / 2) → IsCompact K →
      TendstoUniformlyOn (fun N s => ∑ p ∈ retainedPrimesLe induced.isRetainedPrime N,
        ∑ v ∈ (placesAbove p).filter (fun v => v ∈ S'), ∑ j ∈ Finset.Icc 1 N,
          if j * resDeg v ≤ N then bD v j * (((p ^ resDeg v : ℕ) : ℂ) ^ (-((j : ℂ) * s))) / (j : ℂ) else 0)
        (deletedLogLimit S') atTop K) ∧
    DifferentiableOn ℂ (deletedLogLimit S') (HalfPlaneGt ((1 : ℝ) / 2))

attribute [instance] FieldPrimeContext.instDecEqPlace

/-- Fejér ramp over places of `D` outside a finite deleted set `S'`. -/
noncomputable def FieldPrimeContext.placeFejerRamp (F : FieldPrimeContext) (S' : Finset F.Place) (α X : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊Real.exp X⌋₊, ∑ v ∈ (F.placesAbove p).filter (fun v => v ∉ S'),
    ∑ j ∈ Finset.Icc 1 (⌊X / Real.log 2⌋₊ + 1),
      if j * F.resDeg v ≤ ⌊X / Real.log 2⌋₊ + 1 ∧ (j : ℝ) * Real.log ((p ^ F.resDeg v : ℕ) : ℝ) < X then
        (((X - (j : ℝ) * Real.log ((p ^ F.resDeg v : ℕ) : ℝ)) * Real.log ((p ^ F.resDeg v : ℕ) : ℝ) : ℝ) : ℂ) *
          F.bD v j * Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (((j : ℝ) * Real.log ((p ^ F.resDeg v : ℕ) : ℝ) : ℝ) : ℂ)) else 0
/-- Weighted prime-power sum over places of `D` outside `S'`. -/
noncomputable def FieldPrimeContext.placePowSum (F : FieldPrimeContext) (S' : Finset F.Place) (x : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊x⌋₊, ∑ v ∈ (F.placesAbove p).filter (fun v => v ∉ S'),
    ∑ j ∈ Finset.Icc 1 (⌊Real.log x / Real.log 2⌋₊ + 1),
      if j * F.resDeg v ≤ ⌊Real.log x / Real.log 2⌋₊ + 1 ∧ ((p ^ F.resDeg v : ℕ) : ℝ) ^ j ≤ x then
        ((Real.log ((p ^ F.resDeg v : ℕ) : ℝ) : ℝ) : ℂ) * F.bD v j else 0
/-- Unweighted prime sum over places of `D` outside `S'`. -/
noncomputable def FieldPrimeContext.placePrimeSum (F : FieldPrimeContext) (S' : Finset F.Place) (x : ℝ) : ℂ :=
  ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime ⌊x⌋₊, ∑ v ∈ (F.placesAbove p).filter (fun v => v ∉ S'),
    if ((p ^ F.resDeg v : ℕ) : ℝ) ≤ x then F.bD v 1 else 0
/-- Partial logarithmic Euler sum over places of `D` outside `S'`. -/
noncomputable def FieldPrimeContext.placeLogEulerPartial (F : FieldPrimeContext) (S' : Finset F.Place) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ retainedPrimesLe F.induced.isRetainedPrime N, ∑ v ∈ (F.placesAbove p).filter (fun v => v ∉ S'),
    ∑ j ∈ Finset.Icc 1 N, if j * F.resDeg v ≤ N then F.bD v j * (((p ^ F.resDeg v : ℕ) : ℂ) ^ (-((j : ℂ) * s))) / (j : ℂ) else 0

/-! ### 3. Clifford Orbit Comparison, Pure Tensor Comparison, and Global Unitary Action (Thm. 3.4) -/

/-- Sign-grouped torus character lattice acted on by an abstract finite group `GD` (Galois interpretation is external). -/
structure SignGroupedTorusContext where
  GD : Type
  [instGroup : Group GD]
  [instFintype : Fintype GD]
  [instDecEq : DecidableEq GD]
  c : ℕ
  ε : Fin c → (GD →* ℤˣ)
  X : Type
  [instAddCommGroup : AddCommGroup X]
  [instTorsionFree : IsAddTorsionFree X]
  q : (Fin c → ℤ) →+ X
  hSurj : Function.Surjective q
  act : GD → X → X
  hActCompat : ∀ g : GD, ∀ n : Fin c → ℤ, act g (q n) = q (fun i => ((ε i g : ℤ)) * n i)

attribute [instance] SignGroupedTorusContext.instGroup SignGroupedTorusContext.instFintype SignGroupedTorusContext.instDecEq SignGroupedTorusContext.instAddCommGroup SignGroupedTorusContext.instTorsionFree

/-- Stabilizer of a torus character `lam ∈ X` in `GD`. -/
def SignGroupedTorusContext.stabilizer (S : SignGroupedTorusContext) (lam : S.X) : Set S.GD := {g : S.GD | S.act g lam = lam}
/-- Monomial character `∏_i (lineEigen i)^(n' i)`. -/
noncomputable def monomialCharacter {c : ℕ} (n' : Fin c → ℤ) (lineEigen : Fin c → ℂ) : ℂ := ∏ i : Fin c, (lineEigen i) ^ (n' i)
/-- Ordered matrix product of `k` successive steps starting from coset `y`. -/
def orbitMatrixProd {G : Type*} [Group G] {Δ : Subgroup G} {n : ℕ}
    (step : (G ⧸ Δ) → Matrix (Fin n) (Fin n) ℂ) (a : G) : ℕ → (G ⧸ Δ) → Matrix (Fin n) (Fin n) ℂ
  | 0, _ => 1
  | k + 1, y => step (a ^ k • y) * orbitMatrixProd step a k y
/-- Ordered scalar product of `k` successive steps starting from coset `y`. -/
def orbitScalarProd {G : Type*} [Group G] {Δ : Subgroup G} (step : (G ⧸ Δ) → ℂ) (a : G) : ℕ → (G ⧸ Δ) → ℂ
  | 0, _ => 1
  | k + 1, y => step (a ^ k • y) * orbitScalarProd step a k y

/-- Induced block-permutation Clifford orbit data comparing `K` and `H` Frobenius traces. -/
structure CliffordOrbitContext (Place : Type) where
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
  (nonCMDim rhoDim : Fin numOrbits → ℕ)
  (stepK stepH conjMat conjMatInv : ∀ o, Place → (signTorus.GD ⧸ stab o) → Matrix (Fin (nonCMDim o)) (Fin (nonCMDim o)) ℂ)
  hStepKUnitary : ∀ o v y, stepK o v y * (stepK o v y)ᴴ = 1
  hConjInv : ∀ o v y, conjMat o v y * conjMatInv o v y = 1
  hConjInv' : ∀ o v y, conjMatInv o v y * conjMat o v y = 1
  hStepConj : ∀ o v y, stepH o v y = conjMat o v (frobLabel v • y) * stepK o v y * conjMatInv o v y
  (stepEK stepEH : ∀ o, Place → (signTorus.GD ⧸ stab o) → Fin signTorus.c → ℂ)
  hStepEKUnit : ∀ o v y i, ‖stepEK o v y i‖ = 1
  hStepEHUnit : ∀ o v y i, ‖stepEH o v y i‖ = 1
  hFirstReturnCMAgree : ∀ o v y i, (∀ g ∈ signTorus.stabilizer (lam o), signTorus.ε i g = 1) →
    orbitScalarProd (fun z => stepEH o v z i) (frobLabel v) (Function.minimalPeriod (fun q : signTorus.GD ⧸ stab o => frobLabel v • q) y) y =
    orbitScalarProd (fun z => stepEK o v z i) (frobLabel v) (Function.minimalPeriod (fun q : signTorus.GD ⧸ stab o => frobLabel v • q) y) y
  rho : ∀ o, UnitaryMatrixRep (stab o) (rhoDim o)
  isTrivialBType : Fin numOrbits → Prop
  [instDecTriv : DecidablePred isTrivialBType]

attribute [instance] CliffordOrbitContext.instDecMemStab CliffordOrbitContext.instDecTriv

/-- Coset return element `(Quotient.out y)⁻¹ * (frobLabel v)^j * Quotient.out y`. -/
noncomputable def CliffordOrbitContext.cosetReturn {Place : Type} (C : CliffordOrbitContext Place)
    (o : Fin C.numOrbits) (v : Place) (j : ℕ) (y : C.signTorus.GD ⧸ C.stab o) : C.signTorus.GD :=
  (Quotient.out y)⁻¹ * (C.frobLabel v) ^ j * Quotient.out y
/-- Predicate that `(frobLabel v)^j` fixes coset `y` modulo `stab o`. -/
def CliffordOrbitContext.fixedCoset {Place : Type} (C : CliffordOrbitContext Place)
    (o : Fin C.numOrbits) (v : Place) (j : ℕ) (y : C.signTorus.GD ⧸ C.stab o) : Prop :=
  C.cosetReturn o v j y ∈ C.stab o
noncomputable instance {Place : Type} (C : CliffordOrbitContext Place) (o : Fin C.numOrbits)
    (v : Place) (j : ℕ) (y : C.signTorus.GD ⧸ C.stab o) : Decidable (C.fixedCoset o v j y) :=
  C.instDecMemStab o (C.cosetReturn o v j y)
/-- Induced Clifford orbit trace for a given pair of non-CM matrix and CM scalar step arrows. -/
noncomputable def CliffordOrbitContext.orbitTrace {Place : Type} (C : CliffordOrbitContext Place)
    (step : ∀ o, Place → (C.signTorus.GD ⧸ C.stab o) → Matrix (Fin (C.nonCMDim o)) (Fin (C.nonCMDim o)) ℂ)
    (stepE : ∀ o, Place → (C.signTorus.GD ⧸ C.stab o) → Fin C.signTorus.c → ℂ) (v : Place) (j : ℕ) : ℂ :=
  ∑ o : Fin C.numOrbits, letI : Fintype (C.signTorus.GD ⧸ C.stab o) := Fintype.ofFinite _
    ∑ y : C.signTorus.GD ⧸ C.stab o, if hFix : C.fixedCoset o v j y then
      Matrix.trace (orbitMatrixProd (step o v) (C.frobLabel v) j y) *
      monomialCharacter (C.nLift o) (fun i => orbitScalarProd (fun z => stepE o v z i) (C.frobLabel v) j y) *
      Matrix.trace ((C.rho o).ρ ⟨C.cosetReturn o v j y, hFix⟩) else 0
/-- Induced Clifford trace on the algebraic group side `K`. -/
noncomputable def CliffordOrbitContext.traceK {Place : Type} (C : CliffordOrbitContext Place) (v : Place) (j : ℕ) : ℂ :=
  C.orbitTrace C.stepK C.stepEK v j
/-- Induced Clifford trace on the measurement group side `H`. -/
noncomputable def CliffordOrbitContext.traceH {Place : Type} (C : CliffordOrbitContext Place) (v : Place) (j : ℕ) : ℂ :=
  C.orbitTrace C.stepH C.stepEH v j
/-- Invariant dimension on the `K` side via induced fixed subspaces. -/
noncomputable def CliffordOrbitContext.invDimK {Place : Type} (C : CliffordOrbitContext Place) : ℕ :=
  ∑ o : Fin C.numOrbits, if C.isTrivialBType o then Module.finrank ℂ ((C.rho o).inducedFixedSubspace (C.stab o)) else 0
/-- Invariant dimension on the `H` side via stabilizer fixed subspaces. -/
noncomputable def CliffordOrbitContext.invDimH {Place : Type} (C : CliffordOrbitContext Place) : ℕ :=
  ∑ o : Fin C.numOrbits, if C.isTrivialBType o then Module.finrank ℂ (C.rho o).fixedSubspace else 0
/-- Expected invariant dimension: `evenInvDim` for even weight `w`, and `0` for odd `w`. -/
def expectedInvDim (w : ℤ) (evenInvDim : ℕ) : ℕ := if Even w then evenInvDim else 0

/-- Inputs for Theorem 3.4: normalized pure-tensor comparison over arbitrary finite `D / F`. -/
structure PureTensorComparisonContext where
  scope : MarkedFamilyScope
  weight : ℤ
  evenInvDim : ℕ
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
  hFixedDimMatch : Module.finrank ℂ (linearFixedSubspace actM) = expectedInvDim weight evenInvDim
  complementField : FieldPrimeContext
  clifford : CliffordOrbitContext complementField.Place
  frobElemM : complementField.Place → G_alg
  hLocalTraceMatch : ∀ (v : complementField.Place) (j : ℕ), 1 ≤ j →
    LinearMap.trace ℂ M_space (actM ((frobElemM v) ^ j)) = clifford.traceK v j
  hInvDimMatch : clifford.invDimK = expectedInvDim weight evenInvDim
  hComplementTrace : ∀ (v : complementField.Place) (j : ℕ), 1 ≤ j →
    complementField.bD v j = clifford.traceH v j - (clifford.invDimH : ℂ)
  (L_incomplete zeta_incomplete : ℂ → ℂ)
  hZeta_mero : MeromorphicOn zeta_incomplete (HalfPlaneGt ((1 : ℝ) / 2))
  hEulerAbsoluteConv : ∀ u ∈ HalfPlaneGt 1, L_incomplete (u + (weight : ℂ) / 2) =
    Complex.exp (complementField.induced.logEulerLimit u) * (zeta_incomplete u) ^ (expectedInvDim weight evenInvDim)

attribute [instance] PureTensorComparisonContext.instGroupGAlg PureTensorComparisonContext.instAddM PureTensorComparisonContext.instModM PureTensorComparisonContext.instFinM PureTensorComparisonContext.instAddInd PureTensorComparisonContext.instModInd

/-- Holomorphic unit `exp(logEulerLimit u)` on `Re u > 1/2`. -/
noncomputable def PureTensorComparisonContext.normalizedUnit (C : PureTensorComparisonContext) (u : ℂ) : ℂ :=
  Complex.exp (C.complementField.induced.logEulerLimit u)
/-- Meromorphic continuation of the shifted incomplete L-function on `Re u > 1/2`. -/
noncomputable def PureTensorComparisonContext.continuedL (C : PureTensorComparisonContext) (u : ℂ) : ℂ :=
  C.normalizedUnit u * (C.zeta_incomplete u) ^ (expectedInvDim C.weight C.evenInvDim)

/-- Global unitary `H_D`-representation inputs for Theorem 3.4 (does not force `H = C.complementField.induced.H`
or membership of `h_p` in `supp`; that identification and continuity are external). -/
structure GlobalCliffordRepContext (H : Type) [Group H] where
  C : PureTensorComparisonContext
  H_D : Subgroup H
  label : H_D →* C.clifford.signTorus.GD
  hLabelSurj : Function.Surjective label
  tx : C.complementField.Place → H
  h_p : ℕ → H
  hRetMem : ∀ v, returnElem (tx v) (h_p (C.complementField.ratPrime v)) (C.complementField.resDeg v) ∈ H_D
  hRetLabel : ∀ v, label ⟨returnElem (tx v) (h_p (C.complementField.ratPrime v)) (C.complementField.resDeg v), hRetMem v⟩ = C.clifford.frobLabel v
  liftRep : ∀ o : Fin C.clifford.numOrbits, (C.clifford.signTorus.GD ⧸ C.clifford.stab o) → H_D
  hLiftRepLabel : ∀ o y, label (liftRep o y) = Quotient.out y
  nonCMRep : ∀ o : Fin C.clifford.numOrbits, UnitaryMatrixRep ((C.clifford.stab o).comap label) (C.clifford.nonCMDim o)
  cmCoord : ∀ (o : Fin C.clifford.numOrbits), Fin C.clifford.signTorus.c → ((C.clifford.stab o).comap label) →* ℂ
  hCmUnit : ∀ o i s, star (cmCoord o i s) * cmCoord o i s = 1
  hTrivType : ∀ o, C.clifford.isTrivialBType o → C.clifford.nonCMDim o = 1 ∧
    (∀ s : (C.clifford.stab o).comap label, (nonCMRep o).ρ s = 1) ∧
    (∀ s : (C.clifford.stab o).comap label, (∏ i : Fin C.clifford.signTorus.c, (cmCoord o i s) ^ (C.clifford.nLift o i)) = 1)
  hNonTrivType : ∀ o, ¬ C.clifford.isTrivialBType o → ∀ v : Fin (C.clifford.nonCMDim o) → ℂ,
    (∀ s : (C.clifford.stab o).comap label, label s.1 = 1 →
      ((∏ i : Fin C.clifford.signTorus.c, (cmCoord o i s) ^ (C.clifford.nLift o i)) • (nonCMRep o).ρ s) *ᵥ v = v) → v = 0
  hStepHBind : ∀ (o : Fin C.clifford.numOrbits) (v : C.complementField.Place) (j : ℕ) (_hj : 1 ≤ j)
      (y : C.clifford.signTorus.GD ⧸ C.clifford.stab o) (hFix : C.clifford.fixedCoset o v j y),
    orbitMatrixProd (C.clifford.stepH o v) (C.clifford.frobLabel v) j y =
      (nonCMRep o).ρ ⟨(liftRep o y)⁻¹ * (⟨returnElem (tx v) (h_p (C.complementField.ratPrime v)) (C.complementField.resDeg v), hRetMem v⟩ : H_D) ^ j * liftRep o y,
        by show label _ ∈ C.clifford.stab o; simpa only [CliffordOrbitContext.fixedCoset, CliffordOrbitContext.cosetReturn, map_mul, map_inv, map_pow, hLiftRepLabel, hRetLabel] using hFix⟩
  hStepEHBind : ∀ (o : Fin C.clifford.numOrbits) (v : C.complementField.Place) (j : ℕ) (_hj : 1 ≤ j)
      (y : C.clifford.signTorus.GD ⧸ C.clifford.stab o) (hFix : C.clifford.fixedCoset o v j y) (i : Fin C.clifford.signTorus.c),
    orbitScalarProd (fun z => C.clifford.stepEH o v z i) (C.clifford.frobLabel v) j y =
      cmCoord o i ⟨(liftRep o y)⁻¹ * (⟨returnElem (tx v) (h_p (C.complementField.ratPrime v)) (C.complementField.resDeg v), hRetMem v⟩ : H_D) ^ j * liftRep o y,
        by show label _ ∈ C.clifford.stab o; simpa only [CliffordOrbitContext.fixedCoset, CliffordOrbitContext.cosetReturn, map_mul, map_inv, map_pow, hLiftRepLabel, hRetLabel] using hFix⟩

/-- Return element `returnElem (G.tx v) (G.h_p (ratPrime v)) (resDeg v)` in `G.H_D`. -/
def GlobalCliffordRepContext.retH {H : Type} [Group H] (G : GlobalCliffordRepContext H) (v : G.C.complementField.Place) : G.H_D :=
  ⟨returnElem (G.tx v) (G.h_p (G.C.complementField.ratPrime v)) (G.C.complementField.resDeg v), G.hRetMem v⟩
/-- Conjugated return element `returnElem (G.tx v * h₀) (G.h_p (ratPrime v)) (resDeg v)` in `G.H_D`. -/
def GlobalCliffordRepContext.retHConj {H : Type} [Group H] (G : GlobalCliffordRepContext H) (v : G.C.complementField.Place) (h₀ : G.H_D) : G.H_D :=
  ⟨returnElem (G.tx v * h₀.1) (G.h_p (G.C.complementField.ratPrime v)) (G.C.complementField.resDeg v), by
    have hEq : returnElem (G.tx v * h₀.1) (G.h_p (G.C.complementField.ratPrime v)) (G.C.complementField.resDeg v) = h₀.1⁻¹ * returnElem (G.tx v) (G.h_p (G.C.complementField.ratPrime v)) (G.C.complementField.resDeg v) * h₀.1 := by simp only [returnElem, mul_inv_rev, mul_assoc]
    rw [hEq]; exact G.H_D.mul_mem (G.H_D.mul_mem (G.H_D.inv_mem h₀.2) (G.hRetMem v)) h₀.2⟩

/-! ### 4. All-Representation Joint Sato--Tate (Thm. 3.5) and Strong Tate (Thm. 3.6) -/

/-- Predicate that `f : K → ℂ` is conjugation-invariant (a class function). -/
def IsClassFunction {K : Type*} [Group K] (f : K → ℂ) : Prop := ∀ g k : K, f (g * k * g⁻¹) = f k
/-- Pullback of a function on discrete `Q` along a continuous map `projQ : K → Q`. -/
def pullDiscrete {K Q : Type} [TopologicalSpace K] [TopologicalSpace Q] [DiscreteTopology Q]
    (projQ : K → Q) (hProj : Continuous projQ) (f : Q → ℂ) : C(K, ℂ) :=
  ⟨fun k => f (projQ k), (continuous_of_discreteTopology (f := f)).comp hProj⟩

/-- Inputs for Theorem 3.5: all-representation Joint Sato--Tate on compact `K` and one sample sequence. -/
structure AllRepJointSatoTateContext (K Q Sample : Type)
    [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
    [Group Q] [Fintype Q] [DecidableEq Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [DecidableEq Sample] where
  scope : MarkedFamilyScope
  projQ : K →* Q
  hProjCont : Continuous projQ
  hProjSurj : Function.Surjective projQ
  C : Finset Q
  hConjInv : ∀ g x : Q, x ∈ C → g * x * g⁻¹ ∈ C
  numChars : ℕ
  coeff : Fin numChars → ℂ
  χ : Fin numChars → Q → ℂ
  hIndicatorExpand : ∀ g : Q, (if g ∈ C then (1 : ℂ) else 0) = ∑ i : Fin numChars, coeff i * χ i g
  haarK : C(K, ℂ) →ₗ[ℂ] ℂ
  hHaarOne : haarK 1 = 1
  hHaarLeftInv : ∀ (g : K) (f : C(K, ℂ)),
    haarK ⟨fun k => f (g * k), f.continuous.comp (continuous_const.mul continuous_id)⟩ = haarK f
  hHaarAbs : ∀ f : C(K, ℂ),
    ‖haarK f‖ ≤ (haarK ⟨fun k => (‖f k‖ : ℂ), Complex.continuous_ofReal.comp f.continuous.norm⟩).re
  hHaarMono : ∀ f g : C(K, ℂ), (∀ k : K, (f k).re ≤ (g k).re) → (haarK f).re ≤ (haarK g).re
  samples : ℝ → Finset Sample
  frobK : Sample → K
  IrredIdx : Type
  irredChar : IrredIdx → C(K, ℂ)
  hIrredClass : ∀ j : IrredIdx, IsClassFunction (irredChar j)
  hExactDecomp : ∀ (d : ℕ) (U : UnitaryMatrixRep K d), Continuous (fun k : K => Matrix.trace (U.ρ k)) →
    ∃ (s : Finset IrredIdx) (mult : IrredIdx → ℕ), ∀ k : K, Matrix.trace (U.ρ k) = ∑ j ∈ s, (mult j : ℂ) * irredChar j k
  hIrredDense : ∀ (f : C(K, ℂ)), IsClassFunction f → ∀ (ε : ℝ), 0 < ε →
    ∃ (s : Finset IrredIdx) (c : IrredIdx → ℂ), ∀ k : K, ‖f k - ∑ j ∈ s, c j * irredChar j k‖ ≤ ε
  repComp : IrredIdx → Fin numChars → PureTensorComparisonContext
  placeOf : ∀ (j : IrredIdx) (i : Fin numChars), Sample → (repComp j i).complementField.Place
  hRepTraceK : ∀ (j : IrredIdx) (i : Fin numChars) (v : Sample),
    (repComp j i).clifford.traceK (placeOf j i v) 1 = χ i (projQ (frobK v)) * irredChar j (frobK v)
  hRepHaarEqInv : ∀ (j : IrredIdx) (i : Fin numChars),
    haarK (pullDiscrete projQ hProjCont (χ i) * irredChar j) = ((repComp j i).clifford.invDimK : ℂ)
  hRepSameSampleSum : ∀ (j : IrredIdx) (i : Fin numChars) (x : ℝ),
    (repComp j i).complementField.placePrimeSum ∅ x = ∑ v ∈ samples x, (repComp j i).complementField.bD (placeOf j i v) 1
  trivComp : Fin numChars → PureTensorComparisonContext
  trivPlaceOf : ∀ i : Fin numChars, Sample → (trivComp i).complementField.Place
  hTrivTraceK : ∀ (i : Fin numChars) (v : Sample),
    (trivComp i).clifford.traceK (trivPlaceOf i v) 1 = χ i (projQ (frobK v))
  hTrivHaarEqInv : ∀ i : Fin numChars, haarK (pullDiscrete projQ hProjCont (χ i)) = ((trivComp i).clifford.invDimK : ℂ)
  hTrivSameSampleSum : ∀ (i : Fin numChars) (x : ℝ),
    (trivComp i).complementField.placePrimeSum ∅ x = ∑ v ∈ samples x, (trivComp i).complementField.bD (trivPlaceOf i v) 1
  hPiDGrowth : Tendsto (fun x : ℝ => Real.sqrt x * Real.log (2 * x) / ((samples x).card : ℝ)) atTop (nhds 0)
  hPiDPos : ∀ᶠ x in atTop, (0 : ℝ) < ((samples x).card : ℝ)

section SatoTateHelpers
variable {K Q Sample : Type} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [Group Q] [Fintype Q] [DecidableEq Q] [TopologicalSpace Q] [DiscreteTopology Q] [DecidableEq Sample]
/-- Continuous indicator of conditioning class `C ⊆ Q` pulled back to `K`. -/
def AllRepJointSatoTateContext.indicatorCont (A : AllRepJointSatoTateContext K Q Sample) : C(K, ℂ) :=
  pullDiscrete A.projQ A.hProjCont (fun q => if q ∈ A.C then 1 else 0)
/-- Cardinality of `samples x` (arithmetic place-count interpretation is external). -/
def AllRepJointSatoTateContext.piD (A : AllRepJointSatoTateContext K Q Sample) (x : ℝ) : ℝ := ((A.samples x).card : ℝ)
/-- Cardinality of `samples x` with `projQ (frobK v) ∈ C`. -/
def AllRepJointSatoTateContext.piDC (A : AllRepJointSatoTateContext K Q Sample) (x : ℝ) : ℝ :=
  (((A.samples x).filter (fun v => A.projQ (A.frobK v) ∈ A.C)).card : ℝ)
/-- Sum of `f (frobK v)` over `v ∈ samples x` with `projQ (frobK v) ∈ C`. -/
def AllRepJointSatoTateContext.charSumC (A : AllRepJointSatoTateContext K Q Sample) (f : C(K, ℂ)) (x : ℝ) : ℂ :=
  ∑ v ∈ (A.samples x).filter (fun v => A.projQ (A.frobK v) ∈ A.C), f (A.frobK v)
/-- Haar measure `|C| / |Q|` of `C`. -/
noncomputable def AllRepJointSatoTateContext.muC (A : AllRepJointSatoTateContext K Q Sample) : ℝ :=
  (A.C.card : ℝ) / (Fintype.card Q : ℝ)
/-- Haar integral of `f` restricted to `C`. -/
noncomputable def AllRepJointSatoTateContext.haarIntegral (A : AllRepJointSatoTateContext K Q Sample) (f : C(K, ℂ)) : ℂ :=
  A.haarK (A.indicatorCont * f)
end SatoTateHelpers

/-- Noncrossing perfect matching on `Fin (2 * m)`. -/
@[ext]
structure NoncrossingPairing (m : ℕ) where
  partner : Fin (2 * m) → Fin (2 * m)
  hInvol : ∀ i, partner (partner i) = i
  hNoFix : ∀ i, partner i ≠ i
  hNoncross : ∀ i j : Fin (2 * m), i < j → j < partner i → partner j < partner i

/-- Standard `SL_2`-invariant alternating 2-form on `ℚ^2`. -/
def alt2Form (a b : Fin 2) : ℚ := if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0
/-- Pairwise alternating tensor `ω_P ∈ (ℚ^2)^{⊗ 2m}` of a noncrossing pairing `P`. -/
def NoncrossingPairing.altTensor {m : ℕ} (P : NoncrossingPairing m) : (Fin (2 * m) → Fin 2) → ℚ :=
  fun w => ∏ i : Fin (2 * m), if i < P.partner i then alt2Form (w i) (w (P.partner i)) else 1
/-- Diagonal action of `A : Matrix (Fin 2) (Fin 2) ℚ` contracting with `A(input, output)` in each slot. -/
def sl2TensorAct {m : ℕ} (A : Matrix (Fin 2) (Fin 2) ℚ) (T : (Fin (2 * m) → Fin 2) → ℚ) : (Fin (2 * m) → Fin 2) → ℚ :=
  fun w => ∑ u : Fin (2 * m) → Fin 2, (∏ i : Fin (2 * m), A (u i) (w i)) * T u
/-- `SL_2(ℚ)`-invariant subspace of `(ℚ^2)^{⊗ 2m}`. -/
def sl2TensorInvSubspace (m : ℕ) : Submodule ℚ ((Fin (2 * m) → Fin 2) → ℚ) where
  carrier := {T | ∀ A : Matrix (Fin 2) (Fin 2) ℚ, A.det = 1 → sl2TensorAct A T = T}
  add_mem' ha hb A hA := by
    funext w; simp only [sl2TensorAct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (congrFun (ha A hA) w) (congrFun (hb A hA) w)
  zero_mem' A _ := by funext w; simp only [sl2TensorAct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  smul_mem' r T ha A hA := by
    funext w; change ∑ u, (∏ i, A (u i) (w i)) * (r * T u) = r * T w
    rw [← congrFun (ha A hA) w, sl2TensorAct, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
/-- `p`-fold graded cup product of `p` degree-2 classes with a degree-`d₀` class. -/
def gradedCupFold {H_Y : ℕ → Type} [∀ d, AddCommGroup (H_Y d)] [∀ d, Module ℚ (H_Y d)]
    (cupProd : ∀ {d₁ d₂ : ℕ}, H_Y d₁ →ₗ[ℚ] H_Y d₂ →ₗ[ℚ] H_Y (d₁ + d₂))
    (d₀ : ℕ) : ∀ (p : ℕ), (Fin p → H_Y 2) → H_Y d₀ → H_Y (d₀ + 2 * p)
  | 0, _, z => z
  | p + 1, ys, z => cupProd (gradedCupFold cupProd d₀ p (fun i => ys i.castSucc) z) (ys (Fin.last p))
/-- Total degree `d₀ + 2 * ∑_{i < r} qs i` of a multi-factor graded cup product. -/
def gradedCupDeg (d₀ : ℕ) : ∀ (r : ℕ), (Fin r → ℕ) → ℕ
  | 0, _ => d₀
  | r + 1, qs => gradedCupDeg d₀ r (fun i => qs i.castSucc) + 2 * qs (Fin.last r)
/-- Multi-factor graded cup product of `r` classes of degrees `2 * qs i` with a degree-`d₀` seed. -/
def gradedCupMulti {H_Y : ℕ → Type} [∀ d, AddCommGroup (H_Y d)] [∀ d, Module ℚ (H_Y d)]
    (cupProd : ∀ {d₁ d₂ : ℕ}, H_Y d₁ →ₗ[ℚ] H_Y d₂ →ₗ[ℚ] H_Y (d₁ + d₂))
    (d₀ : ℕ) : ∀ (r : ℕ) (qs : Fin r → ℕ), (∀ i : Fin r, H_Y (2 * qs i)) → H_Y d₀ → H_Y (gradedCupDeg d₀ r qs)
  | 0, _, _, z => z
  | r + 1, qs, xs, z =>
      cupProd (gradedCupMulti cupProd d₀ r (fun i => qs i.castSucc) (fun i => xs i.castSucc) z) (xs (Fin.last r))

/-- Geometric isogeny and Galois descent inputs for Theorem 3.6 (Strong Tate). -/
structure IsogenyGaloisDescentContext (G : Type) [Group G] [Fintype G]
    (H_Y : ℕ → Type) [∀ d, AddCommGroup (H_Y d)] [∀ d, Module ℚ (H_Y d)] [∀ d, FiniteDimensional ℚ (H_Y d)]
    (V_X : Type) [AddCommGroup V_X] [Module ℚ V_X] [FiniteDimensional ℚ V_X] where
  (j deg : ℕ)
  pull : H_Y (2 * j) →ₗ[ℚ] V_X
  push : V_X →ₗ[ℚ] H_Y (2 * j)
  hDegPos : 1 ≤ deg
  hPullPush : ∀ v : V_X, pull (push v) = (deg : ℚ) • v
  act : G → (V_X →ₗ[ℚ] V_X)
  hActOne : ∀ v, act 1 v = v
  hActMul : ∀ g h v, act (g * h) v = act g (act h v)
  (AlgY cmHodgeAlg : ∀ d, Submodule ℚ (H_Y d))
  unitH0 : H_Y 0
  hUnitAlg : unitH0 ∈ AlgY 0
  cupProd : ∀ {d₁ d₂ : ℕ}, H_Y d₁ →ₗ[ℚ] H_Y d₂ →ₗ[ℚ] H_Y (d₁ + d₂)
  hAlgCup : ∀ {d₁ d₂ : ℕ}, ∀ x ∈ AlgY d₁, ∀ y ∈ AlgY d₂, cupProd x y ∈ AlgY (d₁ + d₂)
  deg2Lefschetz : Submodule ℚ (H_Y 2)
  hDeg2Alg : deg2Lefschetz ≤ AlgY 2
  hCMAlg : ∀ d, cmHodgeAlg d ≤ AlgY d
  nonCMIdx : ℕ → Type
  nonCMInvMap : ∀ q : ℕ, nonCMIdx q → ((Fin (2 * q) → Fin 2) → ℚ) →ₗ[ℚ] H_Y (2 * q)
  hAltToLefschetz : ∀ (q : ℕ) (ι : nonCMIdx q) (P : NoncrossingPairing q),
    ∃ ys : Fin q → H_Y 2, (∀ i, ys i ∈ deg2Lefschetz) ∧
      nonCMInvMap q ι P.altTensor = (Nat.zero_add (2 * q)) ▸ gradedCupFold cupProd 0 q ys unitH0
  kunnethTerm : Fin (2 * j + 1) → Submodule ℚ (H_Y (2 * j))
  hKunnethSpan : (⨆ a : Fin (2 * j + 1), kunnethTerm a) = ⊤
  hCentralSL2Fix : ∀ (a : Fin (2 * j + 1)) (v : H_Y (2 * j)), v ∈ kunnethTerm a → ((-1 : ℚ) ^ (a : ℕ)) • v = v
  hEvenKunnethCup : ∀ (p : ℕ) (hp : 2 * p < 2 * j + 1),
    kunnethTerm ⟨2 * p, hp⟩ ≤ Submodule.span ℚ
      {v : H_Y (2 * j) | ∃ (r : ℕ) (qs : Fin r → ℕ) (hDeg : gradedCupDeg (2 * (j - p)) r qs = 2 * j)
        (ι : ∀ i : Fin r, nonCMIdx (qs i)) (xs : ∀ i : Fin r, H_Y (2 * qs i)) (z : H_Y (2 * (j - p))),
        (∀ i : Fin r, 2 * qs i < 2 * j + 1) ∧ (∀ i : Fin r, xs i ∈ (sl2TensorInvSubspace (qs i)).map (nonCMInvMap (qs i) (ι i))) ∧
        z ∈ cmHodgeAlg (2 * (j - p)) ∧ v = hDeg ▸ gradedCupMulti cupProd (2 * (j - p)) r qs xs z}
  hAlgStable : ∀ g : G, ∀ v ∈ (AlgY (2 * j)).map pull, act g v ∈ (AlgY (2 * j)).map pull

section StrongTateHelpers
variable {G : Type} [Group G] [Fintype G]
  {H_Y : ℕ → Type} [∀ d, AddCommGroup (H_Y d)] [∀ d, Module ℚ (H_Y d)] [∀ d, FiniteDimensional ℚ (H_Y d)]
  {V_X : Type} [AddCommGroup V_X] [Module ℚ V_X] [FiniteDimensional ℚ V_X]
/-- `G`-invariant (Tate) subspace of `V_X`. -/
def IsogenyGaloisDescentContext.tateSubspace (C : IsogenyGaloisDescentContext G H_Y V_X) : Submodule ℚ V_X where
  carrier := {v : V_X | ∀ g : G, C.act g v = v}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero (C.act g)
  smul_mem' r _ ha g := by rw [map_smul, ha g]
/-- Rational algebraic cycle subspace `pull(AlgY (2j)) ∩ tateSubspace`. -/
def IsogenyGaloisDescentContext.rationalCycleSubspace (C : IsogenyGaloisDescentContext G H_Y V_X) : Submodule ℚ V_X :=
  ((C.AlgY (2 * C.j)).map C.pull) ⊓ C.tateSubspace
end StrongTateHelpers

/-- Analytic Strong Tate input instantiating Theorem 3.4 at weight `2 * j`. -/
structure StrongTateAnalyticContext where
  j : ℕ
  comp : PureTensorComparisonContext
  hWeightEq : comp.weight = (2 * j : ℤ)
  hZetaPole1 : meromorphicOrderAt comp.zeta_incomplete 1 = (-1 : ℤ)

/-! ### 5. Common CM Field Completion and GRH over `F` (Thm. 4.1) -/

/-- Pairwise symmetric-power and Artin twist representation data for Section 4. -/
structure PairRepresentationData where
  scope : CompletedPairScope
  isQuadTwist : Prop
  [instDecQuadTwist : Decidable isQuadTwist]
  GalP : Type
  [instGroupGalP : Group GalP]
  [instFintypeGalP : Fintype GalP]
  GalP' : Type
  [instGroupGalP' : Group GalP']
  [instFintypeGalP' : Fintype GalP']
  resP : GalP' →* GalP
  hResSurj : Function.Surjective resP
  δ : GalP' →* ℤˣ
  V_tau : Type
  [instAddTau : AddCommGroup V_tau]
  [instModTau : Module ℂ V_tau]
  [instFinTau : FiniteDimensional ℂ V_tau]
  τ_P : GalP → (V_tau →ₗ[ℂ] V_tau)
  hTauOne : ∀ v, τ_P 1 v = v
  hTauMul : ∀ g h v, τ_P (g * h) v = τ_P g (τ_P h v)

attribute [instance] PairRepresentationData.instDecQuadTwist PairRepresentationData.instGroupGalP PairRepresentationData.instFintypeGalP PairRepresentationData.instGroupGalP' PairRepresentationData.instFintypeGalP' PairRepresentationData.instAddTau PairRepresentationData.instModTau PairRepresentationData.instFinTau

/-- Inflated Artin action `τ_P ∘ resP` on `V_tau`. -/
def PairRepresentationData.τ (P : PairRepresentationData) (g : P.GalP') : P.V_tau →ₗ[ℂ] P.V_tau := P.τ_P (P.resP g)
/-- Eigenspace of `τ` on `V_tau` matching the quadratic character `δ^m`. -/
def PairRepresentationData.twistHomSubspace (P : PairRepresentationData) : Submodule ℂ P.V_tau where
  carrier := {v : P.V_tau | ∀ g : P.GalP', P.τ g v = (((P.δ g : ℤ) ^ P.scope.m : ℤ) : ℂ) • v}
  add_mem' ha hb g := by rw [map_add, ha g, hb g, smul_add]
  zero_mem' g := by rw [map_zero, smul_zero]
  smul_mem' r _ ha g := by rw [map_smul, ha g, smul_comm]
/-- Dimension of `twistHomSubspace`. -/
noncomputable def PairRepresentationData.twistHomDim (P : PairRepresentationData) : ℕ := Module.finrank ℂ P.twistHomSubspace
/-- Connected pairing multiplicity (`1` iff `m = n` and either `m = 0` or `isQuadTwist`). -/
def PairRepresentationData.connectedPairingDim (P : PairRepresentationData) : ℕ :=
  if P.scope.m = P.scope.n ∧ (P.scope.m = 0 ∨ P.isQuadTwist) then 1 else 0
/-- Total invariant multiplicity `e = connectedPairingDim * twistHomDim`. -/
noncomputable def PairRepresentationData.invariantDim (P : PairRepresentationData) : ℕ := P.connectedPairingDim * P.twistHomDim
/-- Checks matching field identifiers, signatures, weight, and invariant rank, with each specified
factor present in `C.scope.factors` (membership allows extra entries and one entry can discharge
both slots for equal records; actual field, representation, multiplicity, and dual identifications are external). -/
def CompMatchesPairBase (C : PureTensorComparisonContext) (R : PairRepresentationData) : Prop :=
  C.scope.baseFieldId = R.scope.baseFieldId ∧ C.scope.extFieldId = R.scope.baseFieldId ∧
  C.scope.baseSignature = R.scope.baseSignature ∧ C.scope.extSignature = R.scope.baseSignature ∧
  C.weight = (R.scope.weight : ℤ) ∧ (∀ A₁, R.scope.factor₁ = some A₁ → A₁ ∈ C.scope.factors) ∧
  (∀ A₂, R.scope.factor₂ = some A₂ → A₂ ∈ C.scope.factors) ∧ C.clifford.invDimK = R.invariantDim

/-- Abstract common CM overfield interface: supplied operations/laws for `Y = normalClosure(cmLift P)` and `H' = compositum Y B^{nor}`. -/
structure CommonCMFieldConstruction where
  scope : CompletedPairScope
  FieldId : Type
  subField : FieldId → FieldId → Prop
  hSubRefl : ∀ K, subField K K
  hSubTrans : ∀ {A B C}, subField A B → subField B C → subField A C
  sigOf : FieldId → FieldSignature
  (isGaloisOverQ isSolvableBelow hasCuspidalRealization : FieldId → Prop)
  (fieldF fieldP fieldB_nor fieldY fieldH' : FieldId)
  hSigF : sigOf fieldF = scope.baseSignature
  hSigP : sigOf fieldP = scope.twistSignature
  hFP : subField fieldF fieldP
  hBNorTR : sigOf fieldB_nor = .totallyReal
  hBNorGalois : isGaloisOverQ fieldB_nor
  (cmLift normalClosure : FieldId → FieldId)
  hLiftSub : ∀ K, subField K (cmLift K)
  hLiftCM : ∀ K, IsTotallyRealOrCM (sigOf K) → sigOf (cmLift K) = .cm
  hNormSub : ∀ K, subField K (normalClosure K)
  hNormCM : ∀ K, sigOf K = .cm → sigOf (normalClosure K) = .cm
  hNormGalois : ∀ K, isGaloisOverQ (normalClosure K)
  compositum : FieldId → FieldId → FieldId
  hCompLeft : ∀ A B, subField A (compositum A B)
  hCompRight : ∀ A B, subField B (compositum A B)
  hCompCM : ∀ A B, sigOf A = .cm → sigOf B = .totallyReal → sigOf (compositum A B) = .cm
  hCompGalois : ∀ A B, isGaloisOverQ A → isGaloisOverQ B → isGaloisOverQ (compositum A B)
  hFieldY : fieldY = normalClosure (cmLift fieldP)
  hFieldH' : fieldH' = compositum fieldY fieldB_nor
  (p₁ p₂ : ℕ)
  hp₁_prime : Nat.Prime p₁
  hp₂_prime : Nat.Prime p₂
  hp_distinct : p₁ ≠ p₂
  unramifiedIn : ℕ → FieldId → Prop
  (splitsInB splitsInBNor : ℕ → Prop)
  hUnramY₁ : unramifiedIn p₁ fieldY
  hUnramY₂ : unramifiedIn p₂ fieldY
  hSplit₁ : splitsInB p₁
  hSplit₂ : splitsInB p₂
  hSplitToNormal : ∀ p, Nat.Prime p → splitsInB p → splitsInBNor p
  hUnramUpstairs : ∀ p, unramifiedIn p fieldY → splitsInBNor p → unramifiedIn p fieldH'
  solvableDepth : FieldId → ℕ
  hH'Solvable : isSolvableBelow fieldH'
  hTopAutomorphy : sigOf fieldH' = .cm → Nat.Prime p₁ → Nat.Prime p₂ → p₁ ≠ p₂ →
    unramifiedIn p₁ fieldH' → unramifiedIn p₂ fieldH' → splitsInBNor p₁ → splitsInBNor p₂ → hasCuspidalRealization fieldH'
  chainAt : ∀ K, subField fieldF K → subField K fieldH' → isSolvableBelow K → (Fin (solvableDepth K + 1) → FieldId)
  hChainStart : ∀ K hFK hKH hSolv, chainAt K hFK hKH hSolv ⟨0, Nat.zero_lt_succ _⟩ = fieldH'
  hChainEnd : ∀ K hFK hKH hSolv, chainAt K hFK hKH hSolv ⟨solvableDepth K, Nat.lt_succ_self _⟩ = K
  hCyclicStep : ∀ K hFK hKH hSolv (idx : ℕ) (hIdx : idx < solvableDepth K),
    hasCuspidalRealization (chainAt K hFK hKH hSolv ⟨idx, Nat.lt_succ_of_lt hIdx⟩) →
    hasCuspidalRealization (chainAt K hFK hKH hSolv ⟨idx + 1, Nat.succ_lt_succ hIdx⟩)

/-- Signed Brauer product data on an abstract finite group `GalH'` with `fixedField` laws (Galois interpretation is external). -/
structure BrauerProductData (R : PairRepresentationData) (A : CommonCMFieldConstruction) where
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
  hBrauerChar : ∀ g : GalH', LinearMap.trace ℂ R.V_tau (R.τ_P (resH' g)) =
    ∑ b : Fin numFactors, (d b : ℂ) * (((Fintype.card (subJ b) : ℂ)⁻¹) *
      ∑ x : GalH', if h : x⁻¹ * g * x ∈ subJ b then (charJ b ⟨x⁻¹ * g * x, h⟩ : ℂ) else 0)
  hSolv : ∀ b, A.isSolvableBelow (fixedField (subJ b))
  (factor factorDual factorEps : Fin numFactors → ℂ → ℂ)
  hFactorMero : ∀ b, A.hasCuspidalRealization (fixedField (subJ b)) → MeromorphicOn (factor b) Set.univ
  hFactorDualMero : ∀ b, A.hasCuspidalRealization (fixedField (subJ b)) → MeromorphicOn (factorDual b) Set.univ
  hFactorEpsUnit : ∀ b, A.hasCuspidalRealization (fixedField (subJ b)) → HolomorphicUnitOn (factorEps b) Set.univ
  hFactorFuncEq : ∀ b, A.hasCuspidalRealization (fixedField (subJ b)) → ∀ u : ℂ, factor b u = factorEps b u * factorDual b (1 - u)

attribute [instance] BrauerProductData.instGroupGalH' BrauerProductData.instFintypeGalH' BrauerProductData.instDecEqGalH' BrauerProductData.instDecMemJ

/-- Completed L-function `Λ(u) = ∏_b factor_b(u)^{d_b}`. -/
noncomputable def BrauerProductData.Λ {R : PairRepresentationData} {A : CommonCMFieldConstruction}
    (B : BrauerProductData R A) (u : ℂ) : ℂ := ∏ b : Fin B.numFactors, (B.factor b u) ^ (B.d b)
/-- Dual completed L-function `Λ_dual(u) = ∏_b factorDual_b(u)^{d_b}`. -/
noncomputable def BrauerProductData.Λ_dual {R : PairRepresentationData} {A : CommonCMFieldConstruction}
    (B : BrauerProductData R A) (u : ℂ) : ℂ := ∏ b : Fin B.numFactors, (B.factorDual b u) ^ (B.d b)
/-- Global epsilon factor `ε(u) = ∏_b factorEps_b(u)^{d_b}`. -/
noncomputable def BrauerProductData.ε {R : PairRepresentationData} {A : CommonCMFieldConstruction}
    (B : BrauerProductData R A) (u : ℂ) : ℂ := ∏ b : Fin B.numFactors, (B.factorEps b u) ^ (B.d b)

/-- Unified Section 4 inputs for Theorem 4.1 (common-field completion, exact endpoint orders, GRH). -/
structure BrauerComplementTransferContext where
  cmField : CommonCMFieldConstruction
  rep : PairRepresentationData
  hRepScope : cmField.scope = rep.scope
  brauer : BrauerProductData rep cmField
  (comp comp_dual : PureTensorComparisonContext)
  hCompMatch : CompMatchesPairBase comp rep
  hCompDualMatch : CompMatchesPairBase comp_dual rep
  (Λ_F ζ_F Γ_F ε_F R_S q_loc q_loc_dual : ℂ → ℂ)
  hΛ_F_mero : MeromorphicOn Λ_F Set.univ
  hζ_F_mero : MeromorphicOn ζ_F Set.univ
  hΓ_F_unit : HolomorphicUnitOn Γ_F (HalfPlaneGt 0)
  hΛ_F_eq_Γζ : ∀ u ∈ HalfPlaneGt 0, Λ_F u = Γ_F u * ζ_F u
  hε_F_unit : HolomorphicUnitOn ε_F Set.univ
  hZetaFuncEq : ∀ u : ℂ, Λ_F u = ε_F u * Λ_F (1 - u)
  hZetaOrdPole1 : meromorphicOrderAt ζ_F 1 = (-1 : ℤ)
  hZetaNoOtherPolesRight : ∀ u : ℂ, (1 : ℝ) / 2 ≤ u.re → u ≠ 1 → (0 : WithTop ℤ) ≤ meromorphicOrderAt Λ_F u
  hZetaRightUnit : ∀ u : ℂ, 1 < u.re → meromorphicOrderAt Λ_F u = (0 : ℤ)
  hZetaOrdAnalyticBoundary : ∀ t : ℝ, t ≠ 0 → AnalyticAt ℂ ζ_F (1 + (t : ℂ) * Complex.I)
  hZetaOrdTrigIneq : ∀ t : ℝ, t ≠ 0 → ∀ᶠ σ : ℝ in nhdsWithin 1 (Set.Ioi 1),
    (1 : ℝ) ≤ ‖ζ_F (σ : ℂ)‖ ^ 3 * ‖ζ_F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 * ‖ζ_F ((σ : ℂ) + (2 * t : ℂ) * Complex.I)‖
  hZetaOpenStripGRH : ∀ u : ℂ, 0 < u.re → u.re < 1 → (0 : WithTop ℤ) < meromorphicOrderAt Λ_F u → u.re = (1 : ℝ) / 2
  hZetaNotIdentZero : ∀ u : ℂ, meromorphicOrderAt Λ_F u ≠ ⊤
  hRS_unit : HolomorphicUnitOn R_S (HalfPlaneGt 0)
  hCompZetaEq : ∀ u ∈ HalfPlaneGt 1, comp.zeta_incomplete u = R_S u * ζ_F u
  hCompDualZetaEq : ∀ u ∈ HalfPlaneGt 1, comp_dual.zeta_incomplete u = R_S u * ζ_F u
  hZetaRightNe : ∀ u ∈ HalfPlaneGt 1, ζ_F u ≠ 0
  hq_loc_unit : HolomorphicUnitOn q_loc (HalfPlaneGt 0)
  hq_loc_dual_unit : HolomorphicUnitOn q_loc_dual (HalfPlaneGt 0)
  hLocalEulerMatch : ∀ u ∈ HalfPlaneGt 1, brauer.Λ u = q_loc u * comp.L_incomplete (u + (rep.scope.weight : ℂ) / 2)
  hLocalEulerMatchDual : ∀ u ∈ HalfPlaneGt 1, brauer.Λ_dual u = q_loc_dual u * comp_dual.L_incomplete (u + (rep.scope.weight : ℂ) / 2)
  hFejerSmallX : ∀ α : ℝ, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ X : ℝ, 0 ≤ X → X < 1 → (comp.complementField.placeFejerRamp ∅ α X).re ≤ C₀ * X
  hFejerInt : ∀ α z : ℝ, 0 < z →
    IntegrableOn (fun X : ℝ => Real.exp (-z * X) * (comp.complementField.placeFejerRamp ∅ α X).re) (Set.Ioi (0 : ℝ))
  laplaceHol : ℝ → ℂ → ℂ
  hLaplaceHolDiff : ∀ α : ℝ, DifferentiableOn ℂ (laplaceHol α) (HalfPlaneGt 0)
  hLaplaceHolReal : ∀ (α z : ℝ), 0 < z → laplaceHol α (z : ℂ) =
    ((z ^ 2 * ∫ X in Set.Ioi (0 : ℝ), Real.exp (-z * X) * (comp.complementField.placeFejerRamp ∅ α X).re : ℝ) : ℂ)
  hFejerLaplaceRight : ∀ (α z : ℝ), (1 : ℝ) / 2 < z →
    (-(deriv comp.normalizedUnit ((1 : ℂ) / 2 + (z : ℂ) + (α : ℂ) * Complex.I) /
      comp.normalizedUnit ((1 : ℂ) / 2 + (z : ℂ) + (α : ℂ) * Complex.I))).re =
    z ^ 2 * ∫ X in Set.Ioi (0 : ℝ), Real.exp (-z * X) * (comp.complementField.placeFejerRamp ∅ α X).re

/-- Raw quotient `brauer.Λ / Λ_F^e` on `B`. -/
noncomputable def BrauerComplementTransferContext.rawQuotient (B : BrauerComplementTransferContext) (u : ℂ) : ℂ :=
  B.brauer.Λ u / (B.Λ_F u) ^ B.rep.invariantDim
/-- Global meromorphic normal form of `rawQuotient` on `ℂ`. -/
noncomputable def BrauerComplementTransferContext.continuedQuotient (B : BrauerComplementTransferContext) : ℂ → ℂ :=
  toMeromorphicNFOn B.rawQuotient Set.univ

/-! ### 6. Private Translation Helpers to the Companion `RMSatoTate` Proof Library -/

private def toV2_FieldSignature : FieldSignature → RMSatoTate.Defs.FieldSignature
  | .totallyReal => .totallyReal
  | .cm => .cm
  | .mixedSignature => .mixedSignature

private lemma toV2_FieldSignature_inj {a b : FieldSignature}
    (h : toV2_FieldSignature a = toV2_FieldSignature b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private lemma toV2_IsTotallyRealOrCM {s : FieldSignature} (h : IsTotallyRealOrCM s) :
    RMSatoTate.Defs.IsTotallyRealOrCM (toV2_FieldSignature s) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fromV2_IsTotallyRealOrCM {s : FieldSignature}
    (h : RMSatoTate.Defs.IsTotallyRealOrCM (toV2_FieldSignature s)) : IsTotallyRealOrCM s := by
  rcases h with h | h
  · exact Or.inl (toV2_FieldSignature_inj h)
  · exact Or.inr (toV2_FieldSignature_inj h)

private abbrev toV2_RMFactor (A : RealMultiplicationFactor) :
    RMSatoTate.Defs.RealMultiplicationFactor where
  dim := A.dim
  hDimPos := A.hDimPos
  centralizerDimOverE := A.centralizerDimOverE
  geomEndEqRealField := A.geomEndEqRealField
  hGeomEndDim := A.hGeomEndDim

private abbrev toV2_MarkedScope (S : MarkedFamilyScope) :
    RMSatoTate.Defs.MarkedFamilyScope where
  baseFieldId := S.baseFieldId
  baseSignature := toV2_FieldSignature S.baseSignature
  hBase := toV2_IsTotallyRealOrCM S.hBase
  extFieldId := S.extFieldId
  extSignature := toV2_FieldSignature S.extSignature
  factors := S.factors.map toV2_RMFactor

private abbrev toV2_CompletedScope (S : CompletedPairScope) :
    RMSatoTate.Defs.CompletedPairScope where
  baseFieldId := S.baseFieldId
  baseSignature := toV2_FieldSignature S.baseSignature
  hBase := toV2_IsTotallyRealOrCM S.hBase
  twistFieldId := S.twistFieldId
  twistSignature := toV2_FieldSignature S.twistSignature
  hTwist := toV2_IsTotallyRealOrCM S.hTwist
  m := S.m
  n := S.n
  factor₁ := S.factor₁.map toV2_RMFactor
  factor₂ := S.factor₂.map toV2_RMFactor
  hFactor₁ := fun hm => by
    rcases S.hFactor₁ hm with ⟨A₁, h1, h2⟩
    exact ⟨toV2_RMFactor A₁, by simp [h1], h2⟩
  hFactor₂ := fun hn => by
    rcases S.hFactor₂ hn with ⟨A₂, h1, h2⟩
    exact ⟨toV2_RMFactor A₂, by simp [h1], h2⟩

private abbrev toV2_Submodular {α : Type*} [DistribLattice α] [OrderBot α]
    (S : SubmodularCost α) : RMSatoTate.Defs.SubmodularCost α where
  cost := S.cost
  hNonneg := S.hNonneg
  hBot := S.hBot
  hSubmod := S.hSubmod

private abbrev toV2_Unitary {H : Type*} [Group H] {d : ℕ}
    (U : UnitaryMatrixRep H d) : RMSatoTate.Defs.UnitaryMatrixRep H d where
  ρ := U.ρ
  hUnitary := U.hUnitary

private lemma toV2_fixedSubspace {H : Type*} [Group H] {d : ℕ} (U : UnitaryMatrixRep H d) :
    (toV2_Unitary U).fixedSubspace = U.fixedSubspace := by
  ext v; rfl

private lemma toV2_inducedFixedSubspace {G : Type*} [Group G] (Δ : Subgroup G) {d : ℕ}
    (U : UnitaryMatrixRep Δ d) :
    (toV2_Unitary U).inducedFixedSubspace Δ = U.inducedFixedSubspace Δ := by
  ext f; rfl

private abbrev toV2_PrimeEstimate (E : PrimeEstimateContext) :
    RMSatoTate.Defs.PrimeEstimateContext where
  isRetainedPrime := E.isRetainedPrime
  instDecRetained := E.instDecRetained
  H := E.H
  instGroupH := E.instGroupH
  d := E.d
  U := toV2_Unitary E.U
  hNoInv := (toV2_fixedSubspace E.U).trans E.hNoInv
  supp := E.supp
  prob := E.prob
  hProbNonneg := E.hProbNonneg
  hProbSum := E.hProbSum
  eps := E.eps
  hEpsPos := E.hEpsPos
  Profile := E.Profile
  instDistLat := E.instDistLat
  instOrderBot := E.instOrderBot
  submod := toV2_Submodular E.submod
  numSlots := E.numSlots
  profileP := E.profileP
  slotJ := E.slotJ
  hSlotDisj := E.hSlotDisj
  profileR := E.profileR
  profileMassMoment := E.profileMassMoment
  profileR0 := E.profileR0
  profileLin := E.profileLin
  hAreaIneq := E.hAreaIneq
  hQuadExpand := E.hQuadExpand
  hLinZero := fun h => E.hLinZero ((toV2_fixedSubspace E.U).symm.trans h)
  C_scalar := E.C_scalar
  hScalarNonneg := E.hScalarNonneg
  hScalarRect := E.hScalarRect
  C_cost := E.C_cost
  hCostNonneg := E.hCostNonneg
  hProfilePlusSlotsCost := E.hProfilePlusSlotsCost
  hFourierExtract := E.hFourierExtract
  hChebyshevHigher := E.hChebyshevHigher
  logEulerLimit := E.logEulerLimit
  hPartialSummation := E.hPartialSummation

private abbrev toV2_FieldPrime (F : FieldPrimeContext) :
    RMSatoTate.Defs.FieldPrimeContext where
  degD := F.degD
  hDegPos := F.hDegPos
  induced := toV2_PrimeEstimate F.induced
  Place := F.Place
  instDecEqPlace := F.instDecEqPlace
  ratPrime := F.ratPrime
  resDeg := F.resDeg
  hResDegPos := F.hResDegPos
  placesAbove := F.placesAbove
  hPlacesRatPrime := F.hPlacesRatPrime
  hPlacesCard := F.hPlacesCard
  bD := F.bD
  traceBound := F.traceBound
  hTraceBoundNonneg := F.hTraceBoundNonneg
  hTraceBound := F.hTraceBound
  hInducedOrbit := F.hInducedOrbit
  hPlaceHigherBound := F.hPlaceHigherBound
  hPlacePartialSum := F.hPlacePartialSum
  deletedLogLimit := F.deletedLogLimit
  hDeletedLogLimit := F.hDeletedLogLimit

private abbrev toV2_SignTorus (S : SignGroupedTorusContext) :
    RMSatoTate.Defs.SignGroupedTorusContext where
  GD := S.GD
  instGroup := S.instGroup
  instFintype := S.instFintype
  instDecEq := S.instDecEq
  c := S.c
  ε := S.ε
  X := S.X
  instAddCommGroup := S.instAddCommGroup
  instTorsionFree := S.instTorsionFree
  q := S.q
  hSurj := S.hSurj
  act := S.act
  hActCompat := S.hActCompat

private lemma toV2_orbitMatrixProd {G : Type*} [Group G] {Δ : Subgroup G} {n : ℕ}
    (step : (G ⧸ Δ) → Matrix (Fin n) (Fin n) ℂ) (a : G) :
    ∀ k y, RMSatoTate.Defs.orbitMatrixProd step a k y = orbitMatrixProd step a k y
  | 0, _ => rfl
  | k + 1, y => congrArg (step (a ^ k • y) * ·) (toV2_orbitMatrixProd step a k y)

private lemma toV2_orbitScalarProd {G : Type*} [Group G] {Δ : Subgroup G}
    (step : (G ⧸ Δ) → ℂ) (a : G) :
    ∀ k y, RMSatoTate.Defs.orbitScalarProd step a k y = orbitScalarProd step a k y
  | 0, _ => rfl
  | k + 1, y => congrArg (step (a ^ k • y) * ·) (toV2_orbitScalarProd step a k y)

private abbrev toV2_Clifford {Place : Type} (C : CliffordOrbitContext Place) :
    RMSatoTate.Defs.CliffordOrbitContext Place where
  signTorus := toV2_SignTorus C.signTorus
  frobLabel := C.frobLabel
  numOrbits := C.numOrbits
  stab := C.stab
  instDecMemStab := C.instDecMemStab
  lam := C.lam
  hStabSub := C.hStabSub
  nLift := C.nLift
  hNLiftMap := C.hNLiftMap
  hNLiftSurv := C.hNLiftSurv
  nonCMDim := C.nonCMDim
  stepK := C.stepK
  stepH := C.stepH
  hStepKUnitary := C.hStepKUnitary
  conjMat := C.conjMat
  conjMatInv := C.conjMatInv
  hConjInv := C.hConjInv
  hConjInv' := C.hConjInv'
  hStepConj := C.hStepConj
  stepEK := C.stepEK
  stepEH := C.stepEH
  hStepEKUnit := C.hStepEKUnit
  hStepEHUnit := C.hStepEHUnit
  hFirstReturnCMAgree := fun o v y i h => by
    rw [toV2_orbitScalarProd, toV2_orbitScalarProd]
    exact C.hFirstReturnCMAgree o v y i h
  rhoDim := C.rhoDim
  rho := fun o => toV2_Unitary (C.rho o)
  isTrivialBType := C.isTrivialBType
  instDecTriv := C.instDecTriv

private lemma toV2_clifford_traceK {Place : Type} (C : CliffordOrbitContext Place) (v : Place) (j : ℕ) :
    (toV2_Clifford C).traceK v j = C.traceK v j := by
  unfold RMSatoTate.Defs.CliffordOrbitContext.traceK CliffordOrbitContext.traceK
    CliffordOrbitContext.orbitTrace
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hFix : C.fixedCoset o v j y
  · have hFix' : (toV2_Clifford C).fixedCoset o v j y := hFix
    simp only [hFix, hFix', dite_true, toV2_orbitMatrixProd, toV2_orbitScalarProd,
      RMSatoTate.Defs.monomialCharacter, monomialCharacter]
    rfl
  · have hFix' : ¬ (toV2_Clifford C).fixedCoset o v j y := hFix
    simp only [hFix, hFix', dite_false]

private lemma toV2_clifford_traceH {Place : Type} (C : CliffordOrbitContext Place) (v : Place) (j : ℕ) :
    (toV2_Clifford C).traceH v j = C.traceH v j := by
  unfold RMSatoTate.Defs.CliffordOrbitContext.traceH CliffordOrbitContext.traceH
    CliffordOrbitContext.orbitTrace
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hFix : C.fixedCoset o v j y
  · have hFix' : (toV2_Clifford C).fixedCoset o v j y := hFix
    simp only [hFix, hFix', dite_true, toV2_orbitMatrixProd, toV2_orbitScalarProd,
      RMSatoTate.Defs.monomialCharacter, monomialCharacter]
    rfl
  · have hFix' : ¬ (toV2_Clifford C).fixedCoset o v j y := hFix
    simp only [hFix, hFix', dite_false]

private lemma toV2_clifford_invDimK {Place : Type} (C : CliffordOrbitContext Place) :
    (toV2_Clifford C).invDimK = C.invDimK := by
  unfold RMSatoTate.Defs.CliffordOrbitContext.invDimK CliffordOrbitContext.invDimK
  refine Finset.sum_congr rfl fun o _ => ?_
  split_ifs
  · rw [toV2_inducedFixedSubspace]
  · rfl

private lemma toV2_clifford_invDimH {Place : Type} (C : CliffordOrbitContext Place) :
    (toV2_Clifford C).invDimH = C.invDimH := by
  unfold RMSatoTate.Defs.CliffordOrbitContext.invDimH CliffordOrbitContext.invDimH
  refine Finset.sum_congr rfl fun o _ => ?_
  split_ifs
  · rw [toV2_fixedSubspace]
  · rfl

private abbrev toV2_PureTensor (C : PureTensorComparisonContext) :
    RMSatoTate.Defs.PureTensorComparisonContext where
  scope := toV2_MarkedScope C.scope
  parity := { w := C.weight, V := PUnit, evenInvDim := C.evenInvDim }
  G_alg := C.G_alg
  instGroupGAlg := C.instGroupGAlg
  M_space := C.M_space
  instAddM := C.instAddM
  instModM := C.instModM
  instFinM := C.instFinM
  Ind_space := C.Ind_space
  instAddInd := C.instAddInd
  instModInd := C.instModInd
  actM := C.actM
  hActMOne := C.hActMOne
  hActMMul := C.hActMMul
  actInd := C.actInd
  hActIndOne := C.hActIndOne
  hActIndMul := C.hActIndMul
  emb := C.emb
  hEmbInj := C.hEmbInj
  hEmbEquiv := C.hEmbEquiv
  hIndReductive := C.hIndReductive
  hFixedDimMatch := C.hFixedDimMatch
  complementField := toV2_FieldPrime C.complementField
  clifford := toV2_Clifford C.clifford
  frobElemM := C.frobElemM
  hLocalTraceMatch := fun v j hj => by
    rw [toV2_clifford_traceK]
    exact C.hLocalTraceMatch v j hj
  hInvDimMatch := (toV2_clifford_invDimK C.clifford).trans C.hInvDimMatch
  hComplementTrace := fun v j hj => by
    rw [toV2_clifford_traceH, toV2_clifford_invDimH]
    exact C.hComplementTrace v j hj
  L_incomplete := C.L_incomplete
  zeta_incomplete := C.zeta_incomplete
  hZeta_mero := C.hZeta_mero
  hEulerAbsoluteConv := C.hEulerAbsoluteConv


private abbrev toV2_GlobalClifford {H : Type} [Group H] (G : GlobalCliffordRepContext H) :
    RMSatoTate.Defs.GlobalCliffordRepContext where
  C := toV2_PureTensor G.C
  H := H
  H_D := G.H_D
  label := G.label
  hLabelSurj := G.hLabelSurj
  tx := G.tx
  h_p := G.h_p
  hRetMem := G.hRetMem
  hRetLabel := G.hRetLabel
  liftRep := G.liftRep
  hLiftRepLabel := G.hLiftRepLabel
  nonCMRep := fun o => toV2_Unitary (G.nonCMRep o)
  cmCoord := G.cmCoord
  hCmUnit := G.hCmUnit
  hTrivType := G.hTrivType
  hNonTrivType := G.hNonTrivType
  hStepHBind := fun o v j hj y hFix => by
    rw [toV2_orbitMatrixProd]
    exact G.hStepHBind o v j hj y hFix
  hStepEHBind := fun o v j hj y hFix i => by
    rw [toV2_orbitScalarProd]
    exact G.hStepEHBind o v j hj y hFix i

private abbrev toV2_AllRep {K Q Sample : Type}
    [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
    [Group Q] [Fintype Q] [DecidableEq Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [DecidableEq Sample] (A : AllRepJointSatoTateContext K Q Sample) :
    RMSatoTate.Defs.AllRepJointSatoTateContext where
  scope := toV2_MarkedScope A.scope
  K := K
  Q := Q
  projQ := A.projQ
  hProjCont := A.hProjCont
  hProjSurj := A.hProjSurj
  C := A.C
  hConjInv := A.hConjInv
  numChars := A.numChars
  coeff := A.coeff
  χ := A.χ
  hIndicatorExpand := A.hIndicatorExpand
  haarK := A.haarK
  hHaarOne := A.hHaarOne
  hHaarLeftInv := A.hHaarLeftInv
  hHaarAbs := A.hHaarAbs
  hHaarMono := A.hHaarMono
  Sample := Sample
  samples := A.samples
  frobK := A.frobK
  IrredIdx := A.IrredIdx
  irredChar := A.irredChar
  hIrredClass := A.hIrredClass
  hExactDecomp := fun d U hCont => A.hExactDecomp d ⟨U.ρ, U.hUnitary⟩ hCont
  hIrredDense := A.hIrredDense
  repComp := fun j i => toV2_PureTensor (A.repComp j i)
  placeOf := A.placeOf
  hRepTraceK := fun j i v => by
    rw [toV2_clifford_traceK]
    exact A.hRepTraceK j i v
  hRepHaarEqInv := fun j i => by
    rw [toV2_clifford_invDimK]
    exact A.hRepHaarEqInv j i
  hRepSameSampleSum := A.hRepSameSampleSum
  trivComp := fun i => toV2_PureTensor (A.trivComp i)
  trivPlaceOf := A.trivPlaceOf
  hTrivTraceK := fun i v => by
    rw [toV2_clifford_traceK]
    exact A.hTrivTraceK i v
  hTrivHaarEqInv := fun i => by
    rw [toV2_clifford_invDimK]
    exact A.hTrivHaarEqInv i
  hTrivSameSampleSum := A.hTrivSameSampleSum
  hPiDGrowth := A.hPiDGrowth
  hPiDPos := A.hPiDPos

private lemma toV2_gradedCupFold {H_Y : ℕ → Type} [∀ d, AddCommGroup (H_Y d)] [∀ d, Module ℚ (H_Y d)]
    (cupProd : ∀ {d₁ d₂ : ℕ}, H_Y d₁ →ₗ[ℚ] H_Y d₂ →ₗ[ℚ] H_Y (d₁ + d₂)) (d₀ : ℕ) :
    ∀ (p : ℕ) (ys : Fin p → H_Y 2) (z : H_Y d₀),
      RMSatoTate.Defs.gradedCupFold cupProd d₀ p ys z = gradedCupFold cupProd d₀ p ys z
  | 0, _, _ => rfl
  | p + 1, ys, z => congrArg (fun x => cupProd x (ys (Fin.last p)))
      (toV2_gradedCupFold cupProd d₀ p (fun i => ys i.castSucc) z)

private lemma toV2_gradedCupDeg (d₀ : ℕ) :
    ∀ (r : ℕ) (qs : Fin r → ℕ), RMSatoTate.Defs.gradedCupDeg d₀ r qs = gradedCupDeg d₀ r qs
  | 0, _ => rfl
  | r + 1, qs => congrArg (· + 2 * qs (Fin.last r)) (toV2_gradedCupDeg d₀ r (fun i => qs i.castSucc))

private lemma cupProd_heq {H_Y : ℕ → Type} [∀ d, AddCommGroup (H_Y d)] [∀ d, Module ℚ (H_Y d)]
    (cupProd : ∀ {d₁ d₂ : ℕ}, H_Y d₁ →ₗ[ℚ] H_Y d₂ →ₗ[ℚ] H_Y (d₁ + d₂))
    {d₁ d₁' d₂ : ℕ} (hd : d₁ = d₁') {x : H_Y d₁} {x' : H_Y d₁'} (hx : HEq x x') (y : H_Y d₂) :
    HEq (cupProd x y) (cupProd x' y) := by
  subst hd
  cases eq_of_heq hx
  exact HEq.rfl

private lemma toV2_gradedCupMulti {H_Y : ℕ → Type} [∀ d, AddCommGroup (H_Y d)] [∀ d, Module ℚ (H_Y d)]
    (cupProd : ∀ {d₁ d₂ : ℕ}, H_Y d₁ →ₗ[ℚ] H_Y d₂ →ₗ[ℚ] H_Y (d₁ + d₂)) (d₀ : ℕ) :
    ∀ (r : ℕ) (qs : Fin r → ℕ) (xs : ∀ i : Fin r, H_Y (2 * qs i)) (z : H_Y d₀),
      HEq (RMSatoTate.Defs.gradedCupMulti cupProd d₀ r qs xs z) (gradedCupMulti cupProd d₀ r qs xs z)
  | 0, _, _, _ => HEq.rfl
  | r + 1, qs, xs, z =>
      cupProd_heq cupProd (toV2_gradedCupDeg d₀ r (fun i => qs i.castSucc))
        (toV2_gradedCupMulti cupProd d₀ r (fun i => qs i.castSucc) (fun i => xs i.castSucc) z)
        (xs (Fin.last r))

private lemma toV2_sl2InvSub (m : ℕ) :
    RMSatoTate.Defs.sl2TensorInvSubspace m = sl2TensorInvSubspace m := by
  ext T; rfl

private abbrev toV2_Isogeny {G : Type} [Group G] [Fintype G]
    {H_Y : ℕ → Type} [∀ d, AddCommGroup (H_Y d)] [∀ d, Module ℚ (H_Y d)] [∀ d, FiniteDimensional ℚ (H_Y d)]
    {V_X : Type} [AddCommGroup V_X] [Module ℚ V_X] [FiniteDimensional ℚ V_X]
    (C : IsogenyGaloisDescentContext G H_Y V_X) :
    RMSatoTate.Defs.IsogenyGaloisDescentContext where
  j := C.j
  G := G
  H_Y := H_Y
  V_X := V_X
  pull := C.pull
  push := C.push
  deg := C.deg
  hDegPos := C.hDegPos
  hPullPush := C.hPullPush
  act := C.act
  hActOne := C.hActOne
  hActMul := C.hActMul
  AlgY := C.AlgY
  unitH0 := C.unitH0
  hUnitAlg := C.hUnitAlg
  cupProd := C.cupProd
  hAlgCup := C.hAlgCup
  deg2Lefschetz := C.deg2Lefschetz
  hDeg2Alg := C.hDeg2Alg
  cmHodgeAlg := C.cmHodgeAlg
  hCMAlg := C.hCMAlg
  nonCMIdx := C.nonCMIdx
  nonCMInvMap := C.nonCMInvMap
  hAltToLefschetz := fun q ι P => by
    let P' : NoncrossingPairing q := ⟨P.partner, P.hInvol, P.hNoFix, P.hNoncross⟩
    rcases C.hAltToLefschetz q ι P' with ⟨ys, hys, hEq⟩
    refine ⟨ys, hys, ?_⟩
    rw [toV2_gradedCupFold]
    exact hEq
  kunnethTerm := C.kunnethTerm
  hKunnethSpan := C.hKunnethSpan
  hCentralSL2Fix := C.hCentralSL2Fix
  hEvenKunnethCup := fun p hp => by
    refine le_trans (C.hEvenKunnethCup p hp) (Submodule.span_mono ?_)
    rintro v ⟨r, qs, hDeg, ι, xs, z, hqs, hxs, hz, rfl⟩
    refine ⟨r, qs, (toV2_gradedCupDeg (2 * (C.j - p)) r qs).trans hDeg, ι, xs, z, hqs,
      fun i => (toV2_sl2InvSub (qs i)).symm ▸ hxs i, hz, ?_⟩
    exact eq_of_heq ((eqRec_heq _ _).trans ((toV2_gradedCupMulti C.cupProd (2 * (C.j - p)) r qs xs z).symm.trans (eqRec_heq _ _).symm))
  hAlgStable := C.hAlgStable

private abbrev toV2_StrongTateAnalytic (A : StrongTateAnalyticContext) :
    RMSatoTate.Defs.StrongTateAnalyticContext where
  j := A.j
  comp := toV2_PureTensor A.comp
  hWeightEq := A.hWeightEq
  hZetaPole1 := A.hZetaPole1

private abbrev toV2_PairRep (P : PairRepresentationData) :
    RMSatoTate.Defs.PairRepresentationData where
  scope := toV2_CompletedScope P.scope
  isQuadTwist := P.isQuadTwist
  instDecQuadTwist := P.instDecQuadTwist
  GalP := P.GalP
  instGroupGalP := P.instGroupGalP
  instFintypeGalP := P.instFintypeGalP
  GalP' := P.GalP'
  instGroupGalP' := P.instGroupGalP'
  instFintypeGalP' := P.instFintypeGalP'
  resP := P.resP
  hResSurj := P.hResSurj
  δ := P.δ
  V_tau := P.V_tau
  instAddTau := P.instAddTau
  instModTau := P.instModTau
  instFinTau := P.instFinTau
  τ_P := P.τ_P
  hTauOne := P.hTauOne
  hTauMul := P.hTauMul

private lemma toV2_pair_invDim (P : PairRepresentationData) :
    (toV2_PairRep P).invariantDim = P.invariantDim := by
  unfold RMSatoTate.Defs.PairRepresentationData.invariantDim PairRepresentationData.invariantDim
    RMSatoTate.Defs.PairRepresentationData.connectedPairingDim PairRepresentationData.connectedPairingDim
    RMSatoTate.Defs.PairRepresentationData.twistHomDim PairRepresentationData.twistHomDim
  have hSub : (toV2_PairRep P).twistHomSubspace = P.twistHomSubspace := by ext v; rfl
  rw [hSub]

private abbrev toV2_CommonCM (C : CommonCMFieldConstruction) :
    RMSatoTate.Defs.CommonCMFieldConstruction where
  scope := toV2_CompletedScope C.scope
  FieldId := C.FieldId
  subField := C.subField
  hSubRefl := C.hSubRefl
  hSubTrans := C.hSubTrans
  sigOf := fun K => toV2_FieldSignature (C.sigOf K)
  isGaloisOverQ := C.isGaloisOverQ
  fieldF := C.fieldF
  fieldP := C.fieldP
  fieldB_nor := C.fieldB_nor
  hSigF := congrArg toV2_FieldSignature C.hSigF
  hSigP := congrArg toV2_FieldSignature C.hSigP
  hFP := C.hFP
  hBNorTR := congrArg toV2_FieldSignature C.hBNorTR
  hBNorGalois := C.hBNorGalois
  cmLift := C.cmLift
  hLiftSub := C.hLiftSub
  hLiftCM := fun K hK => congrArg toV2_FieldSignature (C.hLiftCM K (fromV2_IsTotallyRealOrCM hK))
  normalClosure := C.normalClosure
  hNormSub := C.hNormSub
  hNormCM := fun K hK => congrArg toV2_FieldSignature (C.hNormCM K (toV2_FieldSignature_inj hK))
  hNormGalois := C.hNormGalois
  compositum := C.compositum
  hCompLeft := C.hCompLeft
  hCompRight := C.hCompRight
  hCompCM := fun A B hA hB => congrArg toV2_FieldSignature
    (C.hCompCM A B (toV2_FieldSignature_inj hA) (toV2_FieldSignature_inj hB))
  hCompGalois := C.hCompGalois
  p₁ := C.p₁
  p₂ := C.p₂
  hp₁_prime := C.hp₁_prime
  hp₂_prime := C.hp₂_prime
  hp_distinct := C.hp_distinct
  unramifiedIn := C.unramifiedIn
  splitsInB := C.splitsInB
  splitsInBNor := C.splitsInBNor
  hUnramY₁ := C.hFieldY ▸ C.hUnramY₁
  hUnramY₂ := C.hFieldY ▸ C.hUnramY₂
  hSplit₁ := C.hSplit₁
  hSplit₂ := C.hSplit₂
  hSplitToNormal := C.hSplitToNormal
  hUnramUpstairs := fun p h1 h2 => by
    have h1' : C.unramifiedIn p C.fieldY := C.hFieldY.symm ▸ h1
    have h3 := C.hUnramUpstairs p h1' h2
    rw [C.hFieldH', C.hFieldY] at h3
    exact h3
  solvableDepth := C.solvableDepth
  isSolvableBelow := C.isSolvableBelow
  hH'Solvable := by
    have h := C.hH'Solvable
    rw [C.hFieldH', C.hFieldY] at h
    exact h
  hasCuspidalRealization := C.hasCuspidalRealization
  hTopAutomorphy := fun hSig hp1 hp2 hne hu1 hu2 hs1 hs2 => by
    have hEq : C.compositum (C.normalClosure (C.cmLift C.fieldP)) C.fieldB_nor = C.fieldH' := by
      rw [C.hFieldH', C.hFieldY]
    rw [hEq] at hSig hu1 hu2 ⊢
    exact C.hTopAutomorphy (toV2_FieldSignature_inj hSig) hp1 hp2 hne hu1 hu2 hs1 hs2
  chainAt := fun K hFK hKH hSolv =>
    C.chainAt K hFK (by rwa [C.hFieldH', C.hFieldY]) hSolv
  hChainStart := fun K hFK hKH hSolv =>
    (C.hChainStart K hFK (by rwa [C.hFieldH', C.hFieldY]) hSolv).trans (by rw [C.hFieldH', C.hFieldY])
  hChainEnd := fun K hFK hKH hSolv =>
    C.hChainEnd K hFK (by rwa [C.hFieldH', C.hFieldY]) hSolv
  hCyclicStep := fun K hFK hKH hSolv idx hIdx hStep =>
    C.hCyclicStep K hFK (by rwa [C.hFieldH', C.hFieldY]) hSolv idx hIdx hStep

private abbrev toV2_BrauerProduct {R : PairRepresentationData} {A : CommonCMFieldConstruction}
    (B : BrauerProductData R A) :
    RMSatoTate.Defs.BrauerProductData (toV2_PairRep R) (toV2_CommonCM A).toSimultaneousAutomorphyContext where
  GalH' := B.GalH'
  instGroupGalH' := B.instGroupGalH'
  instFintypeGalH' := B.instFintypeGalH'
  instDecEqGalH' := B.instDecEqGalH'
  resH' := B.resH'
  hResH'Surj := B.hResH'Surj
  fixedField := B.fixedField
  hFixedTop := B.hFixedTop
  hFixedBot := by
    change B.fixedField ⊥ = A.compositum (A.normalClosure (A.cmLift A.fieldP)) A.fieldB_nor
    rw [← A.hFieldY, ← A.hFieldH']
    exact B.hFixedBot
  hFixedAnti := B.hFixedAnti
  numFactors := B.numFactors
  d := B.d
  subJ := B.subJ
  instDecMemJ := B.instDecMemJ
  charJ := B.charJ
  hBrauerChar := B.hBrauerChar
  hSolv := B.hSolv
  factor := B.factor
  factorDual := B.factorDual
  factorEps := B.factorEps
  hFactorMero := B.hFactorMero
  hFactorDualMero := B.hFactorDualMero
  hFactorEpsUnit := B.hFactorEpsUnit
  hFactorFuncEq := B.hFactorFuncEq

private abbrev toV2_BrauerTransfer (B : BrauerComplementTransferContext) :
    RMSatoTate.Defs.BrauerComplementTransferContext where
  cmField := toV2_CommonCM B.cmField
  rep := toV2_PairRep B.rep
  hRepScope := congrArg toV2_CompletedScope B.hRepScope
  brauer := toV2_BrauerProduct B.brauer
  comp := toV2_PureTensor B.comp
  comp_dual := toV2_PureTensor B.comp_dual
  hCompBaseField := B.hCompMatch.1
  hCompObsEqBaseField := B.hCompMatch.2.1
  hCompDualBaseField := B.hCompDualMatch.1
  hCompDualObsEqBaseField := B.hCompDualMatch.2.1
  hCompBase := congrArg toV2_FieldSignature B.hCompMatch.2.2.1
  hCompObsEqBase := congrArg toV2_FieldSignature B.hCompMatch.2.2.2.1
  hCompDualBase := congrArg toV2_FieldSignature B.hCompDualMatch.2.2.1
  hCompDualObsEqBase := congrArg toV2_FieldSignature B.hCompDualMatch.2.2.2.1
  hCompWeight := B.hCompMatch.2.2.2.2.1
  hCompDualWeight := B.hCompDualMatch.2.2.2.2.1
  hCompFactor₁ := fun A₁ hA₁ => by
    rcases Option.map_eq_some_iff.mp hA₁ with ⟨A₀, h0, rfl⟩
    exact List.mem_map_of_mem (B.hCompMatch.2.2.2.2.2.1 A₀ h0)
  hCompFactor₂ := fun A₂ hA₂ => by
    rcases Option.map_eq_some_iff.mp hA₂ with ⟨A₀, h0, rfl⟩
    exact List.mem_map_of_mem (B.hCompMatch.2.2.2.2.2.2.1 A₀ h0)
  hCompDualFactor₁ := fun A₁ hA₁ => by
    rcases Option.map_eq_some_iff.mp hA₁ with ⟨A₀, h0, rfl⟩
    exact List.mem_map_of_mem (B.hCompDualMatch.2.2.2.2.2.1 A₀ h0)
  hCompDualFactor₂ := fun A₂ hA₂ => by
    rcases Option.map_eq_some_iff.mp hA₂ with ⟨A₀, h0, rfl⟩
    exact List.mem_map_of_mem (B.hCompDualMatch.2.2.2.2.2.2.1 A₀ h0)
  hCompInv := (toV2_clifford_invDimK B.comp.clifford).trans
    (B.hCompMatch.2.2.2.2.2.2.2.trans (toV2_pair_invDim B.rep).symm)
  hCompDualInv := (toV2_clifford_invDimK B.comp_dual.clifford).trans
    (B.hCompDualMatch.2.2.2.2.2.2.2.trans (toV2_pair_invDim B.rep).symm)
  Λ_F := B.Λ_F
  ζ_F := B.ζ_F
  Γ_F := B.Γ_F
  ε_F := B.ε_F
  hΛ_F_mero := B.hΛ_F_mero
  hζ_F_mero := B.hζ_F_mero
  hΓ_F_unit := B.hΓ_F_unit
  hΛ_F_eq_Γζ := B.hΛ_F_eq_Γζ
  hε_F_unit := B.hε_F_unit
  hZetaFuncEq := B.hZetaFuncEq
  hZetaOrdPole1 := B.hZetaOrdPole1
  hZetaNoOtherPolesRight := B.hZetaNoOtherPolesRight
  hZetaRightUnit := B.hZetaRightUnit
  hZetaOrdAnalyticBoundary := B.hZetaOrdAnalyticBoundary
  hZetaOrdTrigIneq := B.hZetaOrdTrigIneq
  hZetaOpenStripGRH := B.hZetaOpenStripGRH
  hZetaNotIdentZero := B.hZetaNotIdentZero
  R_S := B.R_S
  hRS_unit := B.hRS_unit
  hCompZetaEq := B.hCompZetaEq
  hCompDualZetaEq := B.hCompDualZetaEq
  hZetaRightNe := B.hZetaRightNe
  q_loc := B.q_loc
  q_loc_dual := B.q_loc_dual
  hq_loc_unit := B.hq_loc_unit
  hq_loc_dual_unit := B.hq_loc_dual_unit
  hLocalEulerMatch := B.hLocalEulerMatch
  hLocalEulerMatchDual := B.hLocalEulerMatchDual
  hFejerSmallX := B.hFejerSmallX
  hFejerInt := B.hFejerInt
  laplaceHol := B.laplaceHol
  hLaplaceHolDiff := B.hLaplaceHolDiff
  hLaplaceHolReal := B.hLaplaceHolReal
  hFejerLaplaceRight := B.hFejerLaplaceRight

/-! ### 7. Proved Compared Main Theorems (2.2, 2.3, 3.4, 3.5, 3.6, and Stronger 4.1) -/

/-- Theorem 2.2: Fejér ramp bound, prime-power and prime error bounds, and logarithmic Euler convergence. -/
theorem theorem_2_2_prime_estimates (E : PrimeEstimateContext) :
    (∃ C_U : ℝ, 0 ≤ C_U ∧ ∀ α X : ℝ, 1 ≤ X → (E.fejerRamp α X).re ≤ C_U * X * Real.log (2 + |α|)) ∧
    E.primePowSum =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) ∧
    E.primeSum =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) ∧
    (∀ K : Set ℂ, K ⊆ HalfPlaneGt ((1 : ℝ) / 2) → IsCompact K →
      TendstoUniformlyOn E.logEulerPartial E.logEulerLimit atTop K) ∧
    DifferentiableOn ℂ E.logEulerLimit (HalfPlaneGt ((1 : ℝ) / 2)) :=
  RMSatoTate.Paper.theorem_2_2_prime_estimates (toV2_PrimeEstimate E)

/-- Corollary 2.3: Orbit-reindexed finite-extension bounds, holomorphic unit after arbitrary finite
deletions `S'`, and general finite-dimensional unitary `W` fixed-space subtraction with normalized
weighted power-trace identity linked to `F.bD`. -/
theorem corollary_2_3_field_estimates (F : FieldPrimeContext) (S' : Finset F.Place) :
    (∀ α X, F.placeFejerRamp ∅ α X = F.induced.fejerRamp α X) ∧
    (∀ x, F.placePowSum ∅ x = F.induced.primePowSum x) ∧
    (∀ N s, F.placeLogEulerPartial ∅ N s = F.induced.logEulerPartial N s) ∧
    (∃ C_W : ℝ, 0 ≤ C_W ∧ ∀ α X : ℝ, 1 ≤ X → (F.placeFejerRamp S' α X).re ≤ C_W * X * Real.log (2 + |α|)) ∧
    F.placePowSum S' =O[atTop] (fun x : ℝ => Real.sqrt x * (Real.log (2 * x)) ^ 2) ∧
    F.placePrimeSum S' =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x)) ∧
    (∀ K : Set ℂ, K ⊆ HalfPlaneGt ((1 : ℝ) / 2) → IsCompact K →
      TendstoUniformlyOn (F.placeLogEulerPartial S') (fun u => F.induced.logEulerLimit u - F.deletedLogLimit S' u) atTop K) ∧
    HolomorphicUnitOn (fun u => Complex.exp (F.induced.logEulerLimit u - F.deletedLogLimit S' u)) (HalfPlaneGt ((1 : ℝ) / 2)) ∧
    (∀ {HD : Type} [Group HD] {d : ℕ} (W : UnitaryMatrixRep HD d),
      IsCompl W.fixedSubspace W.fixedOrthComplement ∧
      (∀ w ∈ W.fixedOrthComplement, (∀ g : HD, W.ρ g *ᵥ w = w) → w = 0) ∧
      (∀ g : HD, LinearMap.trace ℂ W.fixedOrthComplement (W.fixedOrthMap g) =
        Matrix.trace (W.ρ g) - (Module.finrank ℂ W.fixedSubspace : ℂ)) ∧
      (∀ (suppW : F.Place → Finset HD) (probW : F.Place → HD → ℝ),
        (∀ v, (∑ h ∈ suppW v, probW v h) = 1) →
        (∀ v j, 1 ≤ j →
          (∑ h ∈ suppW v, (probW v h : ℂ) * LinearMap.trace ℂ W.fixedOrthComplement (W.fixedOrthMap (h ^ j))) =
          (∑ h ∈ suppW v, (probW v h : ℂ) * Matrix.trace (W.ρ (h ^ j))) - (Module.finrank ℂ W.fixedSubspace : ℂ)) ∧
        ((∀ v j, 1 ≤ j → F.bD v j =
            ∑ h ∈ suppW v, (probW v h : ℂ) * LinearMap.trace ℂ W.fixedOrthComplement (W.fixedOrthMap (h ^ j))) ↔
          (∀ v j, 1 ≤ j → F.bD v j =
            (∑ h ∈ suppW v, (probW v h : ℂ) * Matrix.trace (W.ρ (h ^ j))) - (Module.finrank ℂ W.fixedSubspace : ℂ))))) := by
  have hBase := RMSatoTate.Paper.corollary_2_3_field_estimates (toV2_FieldPrime F) S'
  refine ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2, ?_⟩
  intro HD _ d W
  let : Subsingleton (HD ⧸ (⊤ : Subgroup HD)) :=
    ⟨fun a b => Quotient.inductionOn₂' a b fun x y => QuotientGroup.eq.mpr trivial⟩
  let : Finite (HD ⧸ (⊤ : Subgroup HD)) := Finite.of_subsingleton
  let : DecidablePred (· ∈ (⊤ : Subgroup HD)) := fun _ => isTrue trivial
  let W_top : RMSatoTate.Defs.UnitaryMatrixRep (⊤ : Subgroup HD) d :=
    ⟨W.ρ.comp (⊤ : Subgroup HD).subtype, fun g => W.hUnitary g.1⟩
  let P_triv : RMSatoTate.Defs.CosetOrbitPartition HD (⊤ : Subgroup HD) 1 :=
    ⟨{(1 : HD ⧸ (⊤ : Subgroup HD))},
      fun q => ⟨1, Finset.mem_singleton_self _, 0, Subsingleton.elim _ _⟩,
      fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  have hInd := RMSatoTate.Paper.corollary_2_3_induced_orbit_trace_application
    (⊤ : Subgroup HD) W_top 1 P_triv
  have hFixEq : W.fixedSubspace = W_top.fixedSubspace := by
    ext v
    exact ⟨fun hv g => hv g.1, fun hv g => hv ⟨g, trivial⟩⟩
  have hOrthEq : W.fixedOrthComplement = W_top.fixedOrthComplement := by
    ext v
    simp [UnitaryMatrixRep.fixedOrthComplement,
      RMSatoTate.Defs.UnitaryMatrixRep.fixedOrthComplement, hFixEq]
  have hTr : ∀ g : HD, LinearMap.trace ℂ W.fixedOrthComplement (W.fixedOrthMap g) =
      Matrix.trace (W.ρ g) - (Module.finrank ℂ W.fixedSubspace : ℂ) := by
    intro g
    have hMapEq : W.fixedOrthMap g =
        (LinearEquiv.ofEq _ _ hOrthEq.symm).conj (W_top.fixedOrthMap ⟨g, trivial⟩) := by
      ext ⟨w, hw⟩; rfl
    rw [hMapEq, LinearMap.trace_conj', hInd.2.2.2.2 ⟨g, trivial⟩, hFixEq]
    rfl
  refine ⟨by rw [hFixEq, hOrthEq]; exact hInd.2.2.1,
    fun w hw hfix => hInd.2.2.2.1 w (hOrthEq ▸ hw) (fun g => hfix g.1),
    hTr, ?_⟩
  intro suppW probW hProbSum
  have hWeighted : ∀ v j, 1 ≤ j →
      (∑ h ∈ suppW v, (probW v h : ℂ) * LinearMap.trace ℂ W.fixedOrthComplement (W.fixedOrthMap (h ^ j))) =
      (∑ h ∈ suppW v, (probW v h : ℂ) * Matrix.trace (W.ρ (h ^ j))) - (Module.finrank ℂ W.fixedSubspace : ℂ) := by
    intro v j _
    have hNorm : (∑ h ∈ suppW v, (probW v h : ℂ)) = 1 := by exact_mod_cast hProbSum v
    calc ∑ h ∈ suppW v, (probW v h : ℂ) * LinearMap.trace ℂ W.fixedOrthComplement (W.fixedOrthMap (h ^ j))
        = ∑ h ∈ suppW v, (probW v h : ℂ) * (Matrix.trace (W.ρ (h ^ j)) - (Module.finrank ℂ W.fixedSubspace : ℂ)) :=
            Finset.sum_congr rfl fun h _ => by rw [hTr (h ^ j)]
      _ = (∑ h ∈ suppW v, (probW v h : ℂ) * Matrix.trace (W.ρ (h ^ j))) -
            (∑ h ∈ suppW v, (probW v h : ℂ)) * (Module.finrank ℂ W.fixedSubspace : ℂ) := by
            simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = (∑ h ∈ suppW v, (probW v h : ℂ) * Matrix.trace (W.ρ (h ^ j))) -
            (Module.finrank ℂ W.fixedSubspace : ℂ) := by rw [hNorm, one_mul]
  exact ⟨hWeighted, ⟨fun hEq v j hj => (hEq v j hj).trans (hWeighted v j hj),
    fun hEq v j hj => (hEq v j hj).trans (hWeighted v j hj).symm⟩⟩

/-- Theorem 3.4: Complete reducibility, Clifford trace/rank match, and unique meromorphic-germ
continuation on `Re u > 1/2`. -/
theorem theorem_3_4_pure_tensor_comparison (C : PureTensorComparisonContext) :
    IsCompletelyReducible C.actM ∧
    (∀ v : C.complementField.Place, ∀ j : ℕ, 1 ≤ j → C.clifford.traceH v j = C.clifford.traceK v j) ∧
    C.clifford.invDimH = expectedInvDim C.weight C.evenInvDim ∧
    HolomorphicUnitOn C.normalizedUnit (HalfPlaneGt ((1 : ℝ) / 2)) ∧
    MeromorphicOn C.continuedL (HalfPlaneGt ((1 : ℝ) / 2)) ∧
    (∀ u ∈ HalfPlaneGt 1, C.continuedL u = C.L_incomplete (u + (C.weight : ℂ) / 2)) ∧
    (∀ L_ext : ℂ → ℂ, MeromorphicOn L_ext (HalfPlaneGt ((1 : ℝ) / 2)) →
      (∀ u ∈ HalfPlaneGt 1, L_ext u = C.L_incomplete (u + (C.weight : ℂ) / 2)) →
      ∀ u ∈ HalfPlaneGt ((1 : ℝ) / 2), L_ext =ᶠ[nhdsWithin u {u}ᶜ] C.continuedL) := by
  have h := RMSatoTate.Paper.theorem_3_4_pure_tensor_comparison (toV2_PureTensor C)
  refine ⟨h.1, fun v j hj => ?_, ?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  · have htr := h.2.1 v j hj
    rwa [toV2_clifford_traceH, toV2_clifford_traceK] at htr
  · have hdim := h.2.2.1
    rwa [toV2_clifford_invDimH] at hdim


/-- Theorem 3.4 (global unitary `H_D`-action): Constructs a single unitary representation `P_H` of `H_D`
matching traces at all positive return powers, fixed-subspace rank, and orthogonal complement traces. -/
theorem theorem_3_4_global_clifford_representation_application {H : Type} [Group H]
    (G : GlobalCliffordRepContext H) :
    ∃ (d : ℕ) (P_H : UnitaryMatrixRep G.H_D d),
      (∀ (v : G.C.complementField.Place) (j : ℕ), 1 ≤ j →
        Matrix.trace (P_H.ρ ((G.retH v) ^ j)) = G.C.clifford.traceH v j ∧
        G.C.clifford.traceH v j = G.C.clifford.traceK v j ∧
        G.C.clifford.traceK v j = LinearMap.trace ℂ G.C.M_space (G.C.actM (G.C.frobElemM v ^ j))) ∧
      (∀ (v : G.C.complementField.Place) (h₀ : G.H_D) (j : ℕ), 1 ≤ j →
        Matrix.trace (P_H.ρ (G.retHConj v h₀ ^ j)) = Matrix.trace (P_H.ρ ((G.retH v) ^ j))) ∧
      Module.finrank ℂ P_H.fixedSubspace = G.C.clifford.invDimH ∧
      G.C.clifford.invDimH = expectedInvDim G.C.weight G.C.evenInvDim ∧
      IsCompl P_H.fixedSubspace P_H.fixedOrthComplement ∧
      (∀ w ∈ P_H.fixedOrthComplement, (∀ g : G.H_D, P_H.ρ g *ᵥ w = w) → w = 0) ∧
      (∀ (v : G.C.complementField.Place) (j : ℕ), 1 ≤ j →
        LinearMap.trace ℂ P_H.fixedOrthComplement (P_H.fixedOrthMap ((G.retH v) ^ j)) = G.C.complementField.bD v j) := by
  rcases RMSatoTate.Paper.theorem_3_4_global_clifford_representation_application (toV2_GlobalClifford G) with
    ⟨d, P_H, h1, h2, h3, h4, h5, h6, h7⟩
  let P_H' : UnitaryMatrixRep G.H_D d := ⟨P_H.ρ, P_H.hUnitary⟩
  have hFixEq : P_H'.fixedSubspace = P_H.fixedSubspace := by ext v; rfl
  have hOrthEq : P_H'.fixedOrthComplement = P_H.fixedOrthComplement := by
    ext v; simp [UnitaryMatrixRep.fixedOrthComplement, RMSatoTate.Defs.UnitaryMatrixRep.fixedOrthComplement, hFixEq]
  refine ⟨d, P_H', fun v j hj => ?_, h2, ?_, ?_, ?_, ?_, fun v j hj => ?_⟩
  · have hv := h1 v j hj
    rwa [toV2_clifford_traceH, toV2_clifford_traceK] at hv
  · rw [hFixEq, h3, toV2_clifford_invDimH]
  · rwa [toV2_clifford_invDimH] at h4
  · rwa [hFixEq, hOrthEq]
  · intro w hw; exact h6 w (hOrthEq ▸ hw)
  · have hv := h7 v j hj
    have hMapEq : P_H'.fixedOrthMap ((G.retH v) ^ j) =
        (LinearEquiv.ofEq _ _ hOrthEq.symm).conj (P_H.fixedOrthMap ((G.retH v) ^ j)) := by
      ext ⟨w, hw⟩; rfl
    rw [hMapEq, LinearMap.trace_conj']
    exact hv

/-- Theorem 3.5: Quantitative `O(√x log(2x))` character discrepancy, conditional Haar equidistribution,
and pushforward along a continuous surjective compact-group homomorphism (form identification is external). -/
theorem theorem_3_5_all_rep_sato_tate_application {K Q Sample : Type}
    [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
    [Group Q] [Fintype Q] [DecidableEq Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [DecidableEq Sample] (A : AllRepJointSatoTateContext K Q Sample) :
    (∀ (d : ℕ) (U : UnitaryMatrixRep K d) (hCont : Continuous (fun k : K => Matrix.trace (U.ρ k))),
      (fun x : ℝ => A.charSumC ⟨fun k => Matrix.trace (U.ρ k), hCont⟩ x -
        (A.piD x : ℂ) * A.haarIntegral ⟨fun k => Matrix.trace (U.ρ k), hCont⟩)
        =O[atTop] (fun x : ℝ => Real.sqrt x * Real.log (2 * x))) ∧
    (A.C.Nonempty → ∀ f : C(K, ℂ), IsClassFunction f →
      Tendsto (fun x : ℝ => A.charSumC f x / (A.piDC x : ℂ)) atTop (nhds (A.haarIntegral f / (A.muC : ℂ)))) ∧
    (∀ (G' : Type) [Group G'] [TopologicalSpace G'] [CompactSpace G'] [IsTopologicalGroup G']
      (φ : K →* G') (hCont : Continuous φ) (hSurj : Function.Surjective φ),
      A.haarK (A.indicatorCont * (1 : C(G', ℂ)).comp ⟨φ, hCont⟩) = (A.muC : ℂ) ∧
      (A.C.Nonempty → ∀ f : C(G', ℂ), IsClassFunction f →
        Tendsto (fun x : ℝ => (∑ v ∈ (A.samples x).filter (fun v => A.projQ (A.frobK v) ∈ A.C), f (φ (A.frobK v))) / (A.piDC x : ℂ))
          atTop (nhds (A.haarK (A.indicatorCont * f.comp ⟨φ, hCont⟩) / (A.muC : ℂ))))) := by
  have h := RMSatoTate.Paper.theorem_3_5_all_rep_sato_tate_application (toV2_AllRep A)
  exact ⟨fun d U hCont => h.1 d (toV2_Unitary U) hCont, h.2.1, h.2.2⟩

/-- Theorem 3.6: At `u = 1`, minus the meromorphic order equals the fixed rank and the rational
cycle rank, given the dimension comparison `hMatchDim`. -/
theorem theorem_3_6_strong_tate {G : Type} [Group G] [Fintype G]
    {H_Y : ℕ → Type} [∀ d, AddCommGroup (H_Y d)] [∀ d, Module ℚ (H_Y d)] [∀ d, FiniteDimensional ℚ (H_Y d)]
    {V_X : Type} [AddCommGroup V_X] [Module ℚ V_X] [FiniteDimensional ℚ V_X]
    (A : StrongTateAnalyticContext) (C : IsogenyGaloisDescentContext G H_Y V_X)
    (hMatchJ : A.j = C.j)
    (hMatchDim : A.comp.evenInvDim = Module.finrank ℚ C.tateSubspace) :
    meromorphicOrderAt A.comp.continuedL 1 = -(Module.finrank ℚ C.tateSubspace : ℤ) ∧
    Module.finrank ℚ C.tateSubspace = Module.finrank ℚ C.rationalCycleSubspace ∧
    C.rationalCycleSubspace = C.tateSubspace :=
  RMSatoTate.Paper.theorem_3_6_strong_tate (toV2_StrongTateAnalytic A) (toV2_Isogeny C) hMatchJ hMatchDim

/-- Theorem 4.1: Common CM overfield completion over `F`, functional equation, entire invariant
quotient nonzero off `Re u = 1/2`, exact endpoint orders at `0` and `1`, and GRH in `u` and `s`. -/
theorem theorem_4_1_brauer_complement_transfer_application
    (B : BrauerComplementTransferContext) :
    (∀ (L z α : ℝ) (c : ℂ), 0 < L → 0 < z →
      z ^ 2 * ∫ X in Set.Ioi (0 : ℝ), Real.exp (-z * X) *
        (if L < X then (((X - L) * L : ℝ) : ℂ) * c *
          Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (L : ℂ)) else 0).re =
      ((L : ℂ) * c * Complex.exp (-((1 : ℂ) / 2 + (z : ℂ) + (α : ℂ) * Complex.I) * (L : ℂ))).re) ∧
    (B.cmField.subField B.cmField.fieldP B.cmField.fieldH' ∧
      B.cmField.subField B.cmField.fieldB_nor B.cmField.fieldH' ∧
      B.cmField.sigOf B.cmField.fieldH' = .cm ∧ B.cmField.isGaloisOverQ B.cmField.fieldH' ∧
      B.cmField.unramifiedIn B.cmField.p₁ B.cmField.fieldH' ∧ B.cmField.unramifiedIn B.cmField.p₂ B.cmField.fieldH' ∧
      B.cmField.splitsInBNor B.cmField.p₁ ∧ B.cmField.splitsInBNor B.cmField.p₂ ∧
      ∀ K, B.cmField.subField B.cmField.fieldF K → B.cmField.subField K B.cmField.fieldH' →
        B.cmField.isSolvableBelow K → B.cmField.hasCuspidalRealization K) ∧
    (Module.finrank ℂ B.rep.V_tau : ℂ) = ∑ b : Fin B.brauer.numFactors, (B.brauer.d b : ℂ) *
      ((Fintype.card B.brauer.GalH' : ℂ) / (Fintype.card (B.brauer.subJ b) : ℂ)) ∧
    MeromorphicOn B.brauer.Λ Set.univ ∧ HolomorphicUnitOn B.brauer.ε Set.univ ∧
    (∀ u : ℂ, B.brauer.Λ u = B.brauer.ε u * B.brauer.Λ_dual (1 - u)) ∧
    Differentiable ℂ B.continuedQuotient ∧
    (∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 → B.continuedQuotient u ≠ 0) ∧
    (∀ u : ℂ, B.brauer.Λ =ᶠ[nhdsWithin u {u}ᶜ] fun z => B.continuedQuotient z * (B.Λ_F z) ^ B.rep.invariantDim) ∧
    meromorphicOrderAt B.brauer.Λ 0 = -(B.rep.invariantDim : ℤ) ∧
    meromorphicOrderAt B.brauer.Λ 1 = -(B.rep.invariantDim : ℤ) ∧
    (∀ u : ℂ, u ≠ 0 → u ≠ 1 → (0 : WithTop ℤ) ≤ meromorphicOrderAt B.brauer.Λ u) ∧
    (∀ u : ℂ, (0 : WithTop ℤ) < meromorphicOrderAt B.brauer.Λ u → u.re = (1 : ℝ) / 2) ∧
    (∀ s : ℂ, (0 : WithTop ℤ) < meromorphicOrderAt (fun z => B.brauer.Λ (z - (B.rep.scope.weight : ℂ) / 2)) s →
      s.re = ((B.rep.scope.weight : ℝ) + 1) / 2) := by
  have h := RMSatoTate.Paper.theorem_4_1_brauer_complement_transfer_application (toV2_BrauerTransfer B)
  have hEq : B.cmField.compositum (B.cmField.normalClosure (B.cmField.cmLift B.cmField.fieldP))
      B.cmField.fieldB_nor = B.cmField.fieldH' := by
    rw [B.cmField.hFieldH', B.cmField.hFieldY]
  have hcm := h.2.1
  dsimp only [RMSatoTate.Defs.CommonCMFieldConstruction.toSimultaneousAutomorphyContext] at hcm
  rw [hEq] at hcm
  have hrest := h.2.2
  have hInvEq := toV2_pair_invDim B.rep
  have hQuotEq : (toV2_BrauerTransfer B).continuedQuotient = B.continuedQuotient := by
    unfold RMSatoTate.Defs.BrauerComplementTransferContext.continuedQuotient
      BrauerComplementTransferContext.continuedQuotient
      RMSatoTate.Defs.BrauerComplementTransferContext.rawQuotient
      BrauerComplementTransferContext.rawQuotient
    simp only [hInvEq]
    rfl
  rw [hQuotEq, hInvEq] at hrest
  exact ⟨h.1, ⟨hcm.1, hcm.2.1, toV2_FieldSignature_inj hcm.2.2.1, hcm.2.2.2.1, hcm.2.2.2.2.1,
    hcm.2.2.2.2.2.1, hcm.2.2.2.2.2.2.1, hcm.2.2.2.2.2.2.2.1, hcm.2.2.2.2.2.2.2.2⟩, hrest⟩

end RMSatoTateRegistry
