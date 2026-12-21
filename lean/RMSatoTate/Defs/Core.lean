-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Lattice
public import RMSatoTate.Defs.Scope

/-!
# Core Algebraic, Group-Theoretic, and Representation Definitions

Definitions and named external-input structures for Sections 2, 3, and 4:
- Slot-indexed block-permutation crossing at fixed local Frobenius label `a` (Prop. 2.1).
- Minimal-period orbit returns, Burnside/Chebotarev surjectivity, and Galois endomorphism
  commutation (Prop. 2.1).
- Submodular profile cost calculus, oscillating mixtures, and unitary trace correlation (Thm. 2.2).
- Arbitrary-group Frobenius reciprocity (no finiteness assumption on `H`) and induced orbit
  trace decomposition (Cor. 2.3).
- Real multiplication plane dichotomy, normal-subgroup-to-global quadratic twist rigidity given
  equal nonzero determinants (openness is part of the application), `Sym^4` invariant in
  `N_{SU(2)}(S^1)`, connected kernel, unconditional sign-grouped character lift, and induced
  block-permutation Clifford orbit comparison using single-step unitary `stepK` matrices and
  `stepH` matrices related via invertible basis-change matrices `conjMat` / `conjMatInv` (not
  required to be unitary), unit-modulus CM scalars `stepEK`/`stepEH`,
  `orbitMatrixProd`/`orbitScalarProd`, actual coset fixation, conjugated ambient powers in
  stabilizers, orbit-coherent first-return traces, and Frobenius-reciprocity induced invariant
  dimensions (Lemmas 3.1--3.3, §3.2 Eqs. (3.1)--(3.2)).
- Double-cover weight parity, finite-group `H^1 = 0` coboundary averaging, pairwise alternating
  2-tensors & PROVED `SL_2`-invariant spanning of `sl2TensorInvSubspace m` (Catalan count +
  leading-word linear independence), and graded `ℚ`-spaces `H_Y : ℕ → Type` with degree-adding
  bilinear products `cupProd`, designated degree-0 seed `unitH0 ∈ AlgY 0` (no unit law required),
  and a spanning family of possibly overlapping submodules `kunnethTerm` with parity and
  even-piece inclusion deriving `AlgY (2 * j) = ⊤` from supplied `hAltToLefschetz`,
  `hKunnethSpan`, and `hEvenKunnethCup` (direct-sum, bidegree, and geometric interpretations are
  external; Theorems 3.4--3.6).
- Separated `GalP'` -> `GalP` Artin inflation + quadratic-character pairing (Remark 4.2) and
  simultaneous potential automorphy with CM Galois `H' ⊇ P` and propagation of cuspidal
  realization along finite sequences of supplied implications (Lemma 4.3).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace RMSatoTate.Defs

/-! ### Section 2.1: Unit quaternions, slot-indexed block crossings (fixed `a`), and returns -/

def unitQuatMat (z w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z, w; -star w, star z]

def IsUnitQuat (z w : ℂ) : Prop :=
  Complex.normSq z + Complex.normSq w = 1

structure BlockPermElem (G I Q : Type*) where
  perm : G
  block : I → Q

def BlockPermElem.comp {G I Q : Type*} [Mul G] [SMul G I] [Mul Q]
    (x y : BlockPermElem G I Q) : BlockPermElem G I Q :=
  ⟨x.perm * y.perm, fun j => x.block (y.perm • j) * y.block j⟩

def BlockPermElem.one {G I Q : Type*} [One G] [One Q] : BlockPermElem G I Q :=
  ⟨1, fun _ => 1⟩

/-- Slot-indexed naturality and phase-transport inputs at a fixed local evaluation with
Frobenius label `a : G` (Chen `2612.04936v1`, Appendices A--F, Eqs. (F.6)--(F.7)). -/
structure MarkedRestrictionCrossing (G I Q : Type*) [Group G] [MulAction G I] [Group Q] (a : G) where
  γ : ℕ → G → I → Q
  u : G → I → Q
  r : I → Q
  r1 : G → I → Q
  hNaturality : ∀ g' j, r (g' • j) * u g' j = u (a * g') j * r1 g' j
  hPhaseTransport : ∀ t g' j, γ t (a * g') j * r1 g' j = γ (t + 1) g' j

def MarkedRestrictionCrossing.phaseElem {G I Q : Type*} [Group G] [MulAction G I] [Group Q] {a : G}
    (M : MarkedRestrictionCrossing G I Q a) (t : ℕ) (g : G) : BlockPermElem G I Q :=
  ⟨g⁻¹, fun j => M.γ t g (g⁻¹ • j) * (M.u g (g⁻¹ • j))⁻¹⟩

def MarkedRestrictionCrossing.frobElem {G I Q : Type*} [Group G] [MulAction G I] [Group Q] {a : G}
    (M : MarkedRestrictionCrossing G I Q a) : BlockPermElem G I Q :=
  ⟨a, fun j => M.r j⟩

def returnElem {H : Type*} [Group H] (tx h_p : H) (f_v : ℕ) : H :=
  tx⁻¹ * h_p ^ f_v * tx

structure MeasurementGroupContext where
  baseSignature : FieldSignature
  G : Type
  [instGroupG : Group G]
  [instFintypeG : Fintype G]
  GD : Subgroup G
  H : Type
  [instGroupH : Group H]
  π : H →* G
  hChebotarev : ∀ g : G, ∃ x : G, x * g * x⁻¹ ∈ π.range
  h_p : H
  x : G
  tx : H
  hLift : π tx = x

attribute [instance] MeasurementGroupContext.instGroupG
attribute [instance] MeasurementGroupContext.instFintypeG
attribute [instance] MeasurementGroupContext.instGroupH

def MeasurementGroupContext.H_D (M : MeasurementGroupContext) : Subgroup M.H :=
  M.GD.comap M.π

noncomputable def MeasurementGroupContext.residueDeg (M : MeasurementGroupContext) : ℕ :=
  Function.minimalPeriod (fun q : M.G ⧸ M.GD => M.π M.h_p • q) (QuotientGroup.mk M.x)

def CommutesWithGaloisEndo {G C Q : Type*} [Monoid G] [MulAction G C] [Monoid Q]
    (b : C → Q) (a : G) (r : Q) : Prop :=
  ∀ c : C, r * b c = b (a • c) * r

/-! ### Section 2.2: Submodular profile splitting, oscillating mixtures, and unitary traces -/

structure SubmodularCost (α : Type*) [DistribLattice α] [OrderBot α] where
  cost : α → ℝ
  hNonneg : ∀ x, 0 ≤ cost x
  hBot : cost ⊥ = 0
  hSubmod : ∀ x y, cost (x ⊓ y) + cost (x ⊔ y) ≤ cost x + cost y

/-- Supplied interval-integral and variation-bound data on `[a, c]` (no `IntervalIntegrable`
hypothesis, derivative law, or random-mixture probability space is enforced by this record). -/
structure OscillatingIntervalData where
  a : ℝ
  c : ℝ
  hac : a ≤ c
  d₁ : ℝ → ℝ
  d₂ : ℝ → ℝ
  d₁' : ℝ → ℝ
  d₂' : ℝ → ℝ
  hFTC₁ : ∀ t ∈ Set.Icc a c, d₁ t = d₁ a + ∫ y in a..t, d₁' y
  hFTC₂ : ∀ t ∈ Set.Icc a c, d₂ t = d₂ a + ∫ y in a..t, d₂' y
  hInit₁ : |d₁ a| ≤ 1
  hInit₂ : |d₂ a| ≤ 1
  hVar₁ : (∫ y in a..c, |d₁' y|) ≤ 1
  hVar₂ : (∫ y in a..c, |d₂' y|) ≤ 1

structure UnitaryMatrixRep (H : Type*) [Group H] (d : ℕ) where
  ρ : H →* Matrix (Fin d) (Fin d) ℂ
  hUnitary : ∀ g : H, ρ g * (ρ g)ᴴ = 1

def UnitaryMatrixRep.fixedSubspace {H : Type*} [Group H] {d : ℕ} (U : UnitaryMatrixRep H d) :
    Submodule ℂ (Fin d → ℂ) where
  carrier := {v : Fin d → ℂ | ∀ g : H, U.ρ g *ᵥ v = v}
  add_mem' ha hb g := by rw [Matrix.mulVec_add, ha g, hb g]
  zero_mem' g := Matrix.mulVec_zero _
  smul_mem' r _ ha g := by rw [Matrix.mulVec_smul, ha g]

def UnitaryMatrixRep.inducedFixedSubspace {G : Type*} [Group G] (Δ : Subgroup G) {d : ℕ}
    (U : UnitaryMatrixRep Δ d) : Submodule ℂ (G → (Fin d → ℂ)) where
  carrier := {f | (∀ (x : G) (s : Δ), f (x * (s : G)) = U.ρ s⁻¹ *ᵥ f x) ∧
                  (∀ (g x : G), f (g * x) = f x)}
  add_mem' ha hb :=
    ⟨fun x s => by simp [Pi.add_apply, ha.1 x s, hb.1 x s, Matrix.mulVec_add],
     fun g x => by simp [Pi.add_apply, ha.2 g x, hb.2 g x]⟩
  zero_mem' :=
    ⟨fun _ _ => by simp [Matrix.mulVec_zero], fun _ _ => rfl⟩
  smul_mem' r _ ha :=
    ⟨fun x s => by simp [Pi.smul_apply, ha.1 x s, Matrix.mulVec_smul],
     fun g x => by simp [Pi.smul_apply, ha.2 g x]⟩

/-! ### Section 2.2 / Cor. 2.3: Arbitrary-group Frobenius reciprocity and orbit trace -/

structure FrobeniusReciprocityContext where
  H : Type
  [instGroupH : Group H]
  HD : Subgroup H
  V_W : Type
  [instAddW : AddCommGroup V_W]
  [instModW : Module ℂ V_W]
  actW : HD → (V_W →ₗ[ℂ] V_W)
  hActOne : ∀ v, actW 1 v = v
  hActMul : ∀ s t v, actW (s * t) v = actW s (actW t v)

attribute [instance] FrobeniusReciprocityContext.instGroupH
attribute [instance] FrobeniusReciprocityContext.instAddW
attribute [instance] FrobeniusReciprocityContext.instModW

def FrobeniusReciprocityContext.IndVec (F : FrobeniusReciprocityContext) : Type :=
  {f : F.H → F.V_W // ∀ (x : F.H) (s : F.HD), f (x * (s : F.H)) = F.actW s⁻¹ (f x)}

structure InducedOrbitData where
  G : Type
  [instGroupG : Group G]
  [instFintypeG : Fintype G]
  [instDecEqG : DecidableEq G]
  GD : Subgroup G
  [instDecMem : DecidablePred (· ∈ GD)]
  numOrbits : ℕ
  orbitLen : Fin numOrbits → ℕ
  hOrbitPos : ∀ v, 1 ≤ orbitLen v
  hDegSum : (∑ v : Fin numOrbits, orbitLen v) = Nat.card (G ⧸ GD)
  dimW : ℕ
  fixedDimW : ℕ
  hFixedLe : fixedDimW ≤ dimW
  traceW : Fin numOrbits → ℕ → ℂ
  traceWPerp : Fin numOrbits → ℕ → ℂ
  hSplitTrace : ∀ v j, traceW v j = (fixedDimW : ℂ) + traceWPerp v j

attribute [instance] InducedOrbitData.instGroupG
attribute [instance] InducedOrbitData.instFintypeG
attribute [instance] InducedOrbitData.instDecEqG
attribute [instance] InducedOrbitData.instDecMem

def InducedOrbitData.inducedTrace (D : InducedOrbitData) (m : ℕ) : ℂ :=
  ∑ v : Fin D.numOrbits,
    if D.orbitLen v ∣ m then (D.orbitLen v : ℂ) * D.traceW v (m / D.orbitLen v) else 0

def InducedOrbitData.inducedTracePerp (D : InducedOrbitData) (m : ℕ) : ℂ :=
  ∑ v : Fin D.numOrbits,
    if D.orbitLen v ∣ m then (D.orbitLen v : ℂ) * D.traceWPerp v (m / D.orbitLen v) else 0

/-! ### Section 3.1: Real multiplication plane dichotomy, normal-subgroup twist, and kernel -/

structure RMPlaneDichotomyInput where
  factor : RealMultiplicationFactor
  hodgeWeight₀ : ℤ
  hodgeWeight₁ : ℤ
  hWeights : hodgeWeight₀ = 0 ∧ hodgeWeight₁ = 1
  hCommDimBounds : 1 ≤ factor.centralizerDimOverE ∧ factor.centralizerDimOverE ≤ 2
  isStronglyIrredSL2 : Prop
  hDim1 : factor.centralizerDimOverE = 1 ↔ isStronglyIrredSL2
  isCMWithCommonSign : Prop
  hDim2 : factor.centralizerDimOverE = 2 ↔ isCMWithCommonSign

/-- Passage from projective equivalence on a normal subgroup `N ≤ Γ` with trivial `PGL₂`
centralizer and equal nonzero determinants on all of `Γ` (`hDetEq`, `hDetNeZero`) to a global
quadratic twist on `Γ` (no topology or openness is required by this record; openness is the
geometric specialization). -/
structure OpenSubgroupTwistContext (Γ : Type*) [Group Γ] where
  ρ₁ : Γ →* Matrix (Fin 2) (Fin 2) ℂ
  ρ₂ : Γ →* Matrix (Fin 2) (Fin 2) ℂ
  hDetEq : ∀ g : Γ, (ρ₁ g).det = (ρ₂ g).det
  hDetNeZero : ∀ g : Γ, (ρ₁ g).det ≠ 0
  N : Subgroup Γ
  hNormal : N.Normal
  cN : N → ℂ
  hcN_ne : ∀ n : N, cN n ≠ 0
  hProjOnN : ∀ n : N, ρ₂ (n : Γ) = cN n • ρ₁ (n : Γ)
  hTrivCent : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.det ≠ 0 →
    (∀ n : N, ∃ s : ℂ, s ≠ 0 ∧ M * ρ₁ (n : Γ) = s • (ρ₁ (n : Γ) * M)) →
    ∃ c : ℂ, M = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)

def sym4X2Y2 : Fin 5 → ℂ := fun k => if k = 2 then 1 else 0

noncomputable def sym4DiagAct (ζ : ℂ) (v : Fin 5 → ℂ) : Fin 5 → ℂ
  | ⟨0, _⟩ => ζ ^ 4 * v 0
  | ⟨1, _⟩ => ζ ^ 2 * v 1
  | ⟨2, _⟩ => v 2
  | ⟨3, _⟩ => ζ⁻¹ ^ 2 * v 3
  | ⟨4, _⟩ => ζ⁻¹ ^ 4 * v 4

noncomputable def sym4AntiDiagAct (ζ : ℂ) (v : Fin 5 → ℂ) : Fin 5 → ℂ
  | ⟨0, _⟩ => ζ ^ 4 * v 4
  | ⟨1, _⟩ => -ζ ^ 2 * v 3
  | ⟨2, _⟩ => v 2
  | ⟨3, _⟩ => -ζ⁻¹ ^ 2 * v 1
  | ⟨4, _⟩ => ζ⁻¹ ^ 4 * v 0

structure ConnectedKernelContext where
  r : ℕ
  c : ℕ
  compactImageFullSU2 : Fin r → Prop
  hEachSU2 : ∀ i : Fin r, (∀ ζ : ℂ, sym4DiagAct ζ sym4X2Y2 = sym4X2Y2 ∧ sym4AntiDiagAct ζ sym4X2Y2 = sym4X2Y2) →
    compactImageFullSU2 i
  distinctNonCM : ∀ i j : Fin r, i ≠ j → Prop
  hPairwiseDistinct : ∀ i j : Fin r, (h : i ≠ j) → distinctNonCM i j h
  compactDerivedIsFullProd : Prop
  hGoursat : (∀ i : Fin r, compactImageFullSU2 i) →
    (∀ i j : Fin r, (h : i ≠ j) → distinctNonCM i j h) →
    compactDerivedIsFullProd
  CharT : Type
  [instAddCommGroup : AddCommGroup CharT]
  [instTorsionFree : IsAddTorsionFree CharT]
  resT : (Fin c → ℤ) →+ CharT
  hResSurj : Function.Surjective resT
  annMeasured : (Fin c → ℤ) → Prop
  hTToMeasured : ∀ n : Fin c → ℤ, resT n = 0 → annMeasured n
  hMeasuredSqToT : ∀ n : Fin c → ℤ, annMeasured n → resT (2 • n) = 0

attribute [instance] ConnectedKernelContext.instAddCommGroup
attribute [instance] ConnectedKernelContext.instTorsionFree

/-! ### Section 3.2: Sign-grouped lift (Lemma 3.3) and induced block-arrow Clifford comparison -/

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
  hActCompat : ∀ g : GD, ∀ n : Fin c → ℤ,
    act g (q n) = q (fun i => ((ε i g : ℤ)) * n i)

attribute [instance] SignGroupedTorusContext.instGroup
attribute [instance] SignGroupedTorusContext.instFintype
attribute [instance] SignGroupedTorusContext.instDecEq
attribute [instance] SignGroupedTorusContext.instAddCommGroup
attribute [instance] SignGroupedTorusContext.instTorsionFree

def SignGroupedTorusContext.stabilizer (S : SignGroupedTorusContext) (lam : S.X) : Set S.GD :=
  {g : S.GD | S.act g lam = lam}

noncomputable def monomialCharacter {c : ℕ} (n' : Fin c → ℤ) (lineEigen : Fin c → ℂ) : ℂ :=
  ∏ i : Fin c, (lineEigen i) ^ (n' i)

def orbitMatrixProd {G : Type*} [Group G] {Δ : Subgroup G} {n : ℕ}
    (step : (G ⧸ Δ) → Matrix (Fin n) (Fin n) ℂ) (a : G) :
    ℕ → (G ⧸ Δ) → Matrix (Fin n) (Fin n) ℂ
  | 0, _ => 1
  | k + 1, y => step (a ^ k • y) * orbitMatrixProd step a k y

def orbitScalarProd {G : Type*} [Group G] {Δ : Subgroup G}
    (step : (G ⧸ Δ) → ℂ) (a : G) : ℕ → (G ⧸ Δ) → ℂ
  | 0, _ => 1
  | k + 1, y => step (a ^ k • y) * orbitScalarProd step a k y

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
  nonCMDim : Fin numOrbits → ℕ
  stepK : ∀ o, Place → (signTorus.GD ⧸ stab o) → Matrix (Fin (nonCMDim o)) (Fin (nonCMDim o)) ℂ
  stepH : ∀ o, Place → (signTorus.GD ⧸ stab o) → Matrix (Fin (nonCMDim o)) (Fin (nonCMDim o)) ℂ
  hStepKUnitary : ∀ o v y, stepK o v y * (stepK o v y)ᴴ = 1
  conjMat : ∀ o, Place → (signTorus.GD ⧸ stab o) → Matrix (Fin (nonCMDim o)) (Fin (nonCMDim o)) ℂ
  conjMatInv : ∀ o, Place → (signTorus.GD ⧸ stab o) → Matrix (Fin (nonCMDim o)) (Fin (nonCMDim o)) ℂ
  hConjInv : ∀ o v y, conjMat o v y * conjMatInv o v y = 1
  hConjInv' : ∀ o v y, conjMatInv o v y * conjMat o v y = 1
  hStepConj : ∀ o v y,
    stepH o v y = conjMat o v (frobLabel v • y) * stepK o v y * conjMatInv o v y
  stepEK : ∀ o, Place → (signTorus.GD ⧸ stab o) → Fin signTorus.c → ℂ
  stepEH : ∀ o, Place → (signTorus.GD ⧸ stab o) → Fin signTorus.c → ℂ
  hStepEKUnit : ∀ o v y i, ‖stepEK o v y i‖ = 1
  hStepEHUnit : ∀ o v y i, ‖stepEH o v y i‖ = 1
  hFirstReturnCMAgree : ∀ o v y i,
    (∀ g ∈ signTorus.stabilizer (lam o), signTorus.ε i g = 1) →
    orbitScalarProd (fun z => stepEH o v z i) (frobLabel v)
      (Function.minimalPeriod (fun q : signTorus.GD ⧸ stab o => frobLabel v • q) y) y =
    orbitScalarProd (fun z => stepEK o v z i) (frobLabel v)
      (Function.minimalPeriod (fun q : signTorus.GD ⧸ stab o => frobLabel v • q) y) y
  rhoDim : Fin numOrbits → ℕ
  rho : ∀ o, UnitaryMatrixRep (stab o) (rhoDim o)
  isTrivialBType : Fin numOrbits → Prop
  [instDecTriv : DecidablePred isTrivialBType]

attribute [instance] CliffordOrbitContext.instDecMemStab
attribute [instance] CliffordOrbitContext.instDecTriv

noncomputable def CliffordOrbitContext.cosetReturn {Place : Type}
    (C : CliffordOrbitContext Place) (o : Fin C.numOrbits) (v : Place) (j : ℕ)
    (y : C.signTorus.GD ⧸ C.stab o) : C.signTorus.GD :=
  (Quotient.out y)⁻¹ * (C.frobLabel v) ^ j * Quotient.out y

def CliffordOrbitContext.fixedCoset {Place : Type}
    (C : CliffordOrbitContext Place) (o : Fin C.numOrbits) (v : Place) (j : ℕ)
    (y : C.signTorus.GD ⧸ C.stab o) : Prop :=
  C.cosetReturn o v j y ∈ C.stab o

noncomputable instance {Place : Type} (C : CliffordOrbitContext Place)
    (o : Fin C.numOrbits) (v : Place) (j : ℕ) (y : C.signTorus.GD ⧸ C.stab o) :
    Decidable (C.fixedCoset o v j y) :=
  C.instDecMemStab o (C.cosetReturn o v j y)

noncomputable def CliffordOrbitContext.firstReturnPeriod {Place : Type}
    (C : CliffordOrbitContext Place) (o : Fin C.numOrbits) (v : Place)
    (y : C.signTorus.GD ⧸ C.stab o) : ℕ :=
  Function.minimalPeriod (fun q : C.signTorus.GD ⧸ C.stab o => C.frobLabel v • q) y

noncomputable def CliffordOrbitContext.traceK {Place : Type} (C : CliffordOrbitContext Place)
    (v : Place) (j : ℕ) : ℂ :=
  ∑ o : Fin C.numOrbits,
    letI : Fintype (C.signTorus.GD ⧸ C.stab o) := Fintype.ofFinite _
    ∑ y : C.signTorus.GD ⧸ C.stab o,
      if hFix : C.fixedCoset o v j y then
        Matrix.trace (orbitMatrixProd (C.stepK o v) (C.frobLabel v) j y) *
        monomialCharacter (C.nLift o)
          (fun i => orbitScalarProd (fun z => C.stepEK o v z i) (C.frobLabel v) j y) *
        Matrix.trace ((C.rho o).ρ ⟨C.cosetReturn o v j y, hFix⟩)
      else 0

noncomputable def CliffordOrbitContext.traceH {Place : Type} (C : CliffordOrbitContext Place)
    (v : Place) (j : ℕ) : ℂ :=
  ∑ o : Fin C.numOrbits,
    letI : Fintype (C.signTorus.GD ⧸ C.stab o) := Fintype.ofFinite _
    ∑ y : C.signTorus.GD ⧸ C.stab o,
      if hFix : C.fixedCoset o v j y then
        Matrix.trace (orbitMatrixProd (C.stepH o v) (C.frobLabel v) j y) *
        monomialCharacter (C.nLift o)
          (fun i => orbitScalarProd (fun z => C.stepEH o v z i) (C.frobLabel v) j y) *
        Matrix.trace ((C.rho o).ρ ⟨C.cosetReturn o v j y, hFix⟩)
      else 0

noncomputable def CliffordOrbitContext.invDimK {Place : Type} (C : CliffordOrbitContext Place) : ℕ :=
  ∑ o : Fin C.numOrbits,
    if C.isTrivialBType o then
      Module.finrank ℂ ((C.rho o).inducedFixedSubspace (C.stab o))
    else 0

noncomputable def CliffordOrbitContext.invDimH {Place : Type} (C : CliffordOrbitContext Place) : ℕ :=
  ∑ o : Fin C.numOrbits,
    if C.isTrivialBType o then Module.finrank ℂ (C.rho o).fixedSubspace else 0

/-! ### Section 3.3: Double-cover parity and finite-group H^1 = 0 coboundary -/

structure DoubleCoverWeightContext where
  w : ℤ
  V : Type
  [instAddCommGroup : AddCommGroup V]
  [instModule : Module ℂ V]
  evenInvDim : ℕ

attribute [instance] DoubleCoverWeightContext.instAddCommGroup
attribute [instance] DoubleCoverWeightContext.instModule

noncomputable def DoubleCoverWeightContext.centralAct (D : DoubleCoverWeightContext) (v : D.V) :
    D.V :=
  ((-1 : ℂ) ^ D.w) • v

def expectedInvDim (w : ℤ) (evenInvDim : ℕ) : ℕ :=
  if Even w then evenInvDim else 0

structure FiniteGroupCocycle (G V : Type*) [Group G] [Fintype G]
    [AddCommGroup V] [Module ℝ V] where
  act : G → V →ₗ[ℝ] V
  hActOne : ∀ v, act 1 v = v
  hActMul : ∀ g h v, act (g * h) v = act g (act h v)
  c : G → V
  hCocycle : ∀ g h, c (g * h) = c g + act g (c h)

/-! ### Section 3.4: Noncrossing-pairing SL_2-invariant spanning & graded Kunneth descent -/

def sl2InvMultiplicity (m : ℕ) : ℕ :=
  if m = 0 then 1 else Nat.choose (2 * m) m - Nat.choose (2 * m) (m - 1)

/-- A noncrossing perfect matching on `Fin (2 * m)`: a fixed-point-free involution `partner`
such that no two arcs cross (`i < j < partner i → partner j < partner i`). -/
@[ext]
structure NoncrossingPairing (m : ℕ) where
  partner : Fin (2 * m) → Fin (2 * m)
  hInvol : ∀ i, partner (partner i) = i
  hNoFix : ∀ i, partner i ≠ i
  hNoncross : ∀ i j : Fin (2 * m), i < j → j < partner i → partner j < partner i

instance (m : ℕ) : Finite (NoncrossingPairing m) :=
  Finite.of_injective (fun P : NoncrossingPairing m => P.partner)
    (fun _ _ h => NoncrossingPairing.ext h)

/-- Canonical leading word of a noncrossing pairing `P`: `0` at every left endpoint
(`i < P.partner i`) and `1` at every right endpoint (`P.partner i < i`). -/
def NoncrossingPairing.leadingWord {m : ℕ} (P : NoncrossingPairing m) : Fin (2 * m) → Fin 2 :=
  fun i => if i < P.partner i then 0 else 1

/-- Standard `SL_2`-invariant alternating 2-form on `ℚ^2`. -/
def alt2Form (a b : Fin 2) : ℚ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

/-- Pairwise alternating tensor `ω_P ∈ (ℚ^2)^{⊗ 2m}` attached to a noncrossing pairing `P`. -/
def NoncrossingPairing.altTensor {m : ℕ} (P : NoncrossingPairing m) :
    (Fin (2 * m) → Fin 2) → ℚ :=
  fun w => ∏ i : Fin (2 * m), if i < P.partner i then alt2Form (w i) (w (P.partner i)) else 1

/-- Input-first diagonal tensor operator of `A : Matrix (Fin 2) (Fin 2) ℚ` on `(ℚ^2)^{⊗ 2m}`
(contracting with `A (u i) (w i)`, i.e., tensor power of `Aᵀ`: applying the operator for `A` after
that for `B` gives the operator for `B * A`; invariants are unchanged since transposition permutes
`det = 1` matrices). -/
def sl2TensorAct {m : ℕ} (A : Matrix (Fin 2) (Fin 2) ℚ)
    (T : (Fin (2 * m) → Fin 2) → ℚ) : (Fin (2 * m) → Fin 2) → ℚ :=
  fun w => ∑ u : Fin (2 * m) → Fin 2, (∏ i : Fin (2 * m), A (u i) (w i)) * T u

/-- `SL_2(ℚ)`-invariant subspace of `(ℚ^2)^{⊗ 2m}`. -/
def sl2TensorInvSubspace (m : ℕ) : Submodule ℚ ((Fin (2 * m) → Fin 2) → ℚ) where
  carrier := {T | ∀ A : Matrix (Fin 2) (Fin 2) ℚ, A.det = 1 → sl2TensorAct A T = T}
  add_mem' ha hb A hA := by
    funext w
    simp only [sl2TensorAct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (congrFun (ha A hA) w) (congrFun (hb A hA) w)
  zero_mem' A _ := by
    funext w
    simp [sl2TensorAct]
  smul_mem' r T ha A hA := by
    funext w
    simp only [sl2TensorAct, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ u : Fin (2 * m) → Fin 2, (∏ i : Fin (2 * m), A (u i) (w i)) * (r * T u)
          = r * ∑ u : Fin (2 * m) → Fin 2, (∏ i : Fin (2 * m), A (u i) (w i)) * T u := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      _ = r * T w := congrArg (r * ·) (congrFun (ha A hA) w)

/-- `p`-fold graded cup product of `p` degree-2 classes with a degree-`d₀` class, landing in
degree `d₀ + 2 * p`. -/
def gradedCupFold {H_Y : ℕ → Type} [∀ d, AddCommGroup (H_Y d)] [∀ d, Module ℚ (H_Y d)]
    (cupProd : ∀ {d₁ d₂ : ℕ}, H_Y d₁ →ₗ[ℚ] H_Y d₂ →ₗ[ℚ] H_Y (d₁ + d₂))
    (d₀ : ℕ) : ∀ (p : ℕ), (Fin p → H_Y 2) → H_Y d₀ → H_Y (d₀ + 2 * p)
  | 0, _, z => z
  | p + 1, ys, z =>
      cupProd (gradedCupFold cupProd d₀ p (fun i => ys i.castSucc) z) (ys (Fin.last p))

/-- Total degree `d₀ + 2 * ∑_{i < r} qs i` of a multi-factor graded cup product. -/
def gradedCupDeg (d₀ : ℕ) : ∀ (r : ℕ), (Fin r → ℕ) → ℕ
  | 0, _ => d₀
  | r + 1, qs => gradedCupDeg d₀ r (fun i => qs i.castSucc) + 2 * qs (Fin.last r)

/-- Multi-factor graded product multiplying `r` classes `xs i : H_Y (2 * qs i)` with a
degree-`d₀` seed `z : H_Y d₀` via `cupProd` (independence, `SL_2`-invariance, and CM Hodge
interpretations belong to external applications or separate hypotheses such as `hEvenKunnethCup`). -/
def gradedCupMulti {H_Y : ℕ → Type} [∀ d, AddCommGroup (H_Y d)] [∀ d, Module ℚ (H_Y d)]
    (cupProd : ∀ {d₁ d₂ : ℕ}, H_Y d₁ →ₗ[ℚ] H_Y d₂ →ₗ[ℚ] H_Y (d₁ + d₂))
    (d₀ : ℕ) : ∀ (r : ℕ) (qs : Fin r → ℕ),
      (∀ i : Fin r, H_Y (2 * qs i)) → H_Y d₀ → H_Y (gradedCupDeg d₀ r qs)
  | 0, _, _, z => z
  | r + 1, qs, xs, z =>
      cupProd (gradedCupMulti cupProd d₀ r (fun i => qs i.castSucc)
        (fun i => xs i.castSucc) z) (xs (Fin.last r))

/-- Graded cohomology Kunneth-parity + PROVED noncrossing-pairing `SL_2`-invariant spanning +
multi-copy & multi-factor realization + isogeny/Galois descent context (Theorem 3.6). -/
structure IsogenyGaloisDescentContext where
  j : ℕ
  G : Type
  [instGroupG : Group G]
  [instFintypeG : Fintype G]
  H_Y : ℕ → Type
  [instAddHY : ∀ d, AddCommGroup (H_Y d)]
  [instModHY : ∀ d, Module ℚ (H_Y d)]
  [instFinHY : ∀ d, FiniteDimensional ℚ (H_Y d)]
  V_X : Type
  [instAddX : AddCommGroup V_X]
  [instModX : Module ℚ V_X]
  [instFinX : FiniteDimensional ℚ V_X]
  pull : H_Y (2 * j) →ₗ[ℚ] V_X
  push : V_X →ₗ[ℚ] H_Y (2 * j)
  deg : ℕ
  hDegPos : 1 ≤ deg
  hPullPush : ∀ v : V_X, pull (push v) = (deg : ℚ) • v
  act : G → (V_X →ₗ[ℚ] V_X)
  hActOne : ∀ v, act 1 v = v
  hActMul : ∀ g h v, act (g * h) v = act g (act h v)
  /-- Supplied graded subspaces `AlgY d ≤ H_Y d` closed under `cupProd` and designated degree-0
  seed `unitH0 ∈ AlgY 0` (no multiplicative identity law for `unitH0` and no algebraic-cycle
  interpretation are enforced by this record). -/
  AlgY : ∀ d, Submodule ℚ (H_Y d)
  unitH0 : H_Y 0
  hUnitAlg : unitH0 ∈ AlgY 0
  /-- Degree-adding bilinear cup product `H_Y d₁ × H_Y d₂ → H_Y (d₁ + d₂)` preserving `AlgY`. -/
  cupProd : ∀ {d₁ d₂ : ℕ}, H_Y d₁ →ₗ[ℚ] H_Y d₂ →ₗ[ℚ] H_Y (d₁ + d₂)
  hAlgCup : ∀ {d₁ d₂ : ℕ}, ∀ x ∈ AlgY d₁, ∀ y ∈ AlgY d₂, cupProd x y ∈ AlgY (d₁ + d₂)
  /-- Supplied degree-2 submodule `deg2Lefschetz ≤ AlgY 2` (motivated by Lefschetz `(1,1)`
  divisor classes). -/
  deg2Lefschetz : Submodule ℚ (H_Y 2)
  hDeg2Alg : deg2Lefschetz ≤ AlgY 2
  /-- Supplied graded submodules `cmHodgeAlg d ≤ AlgY d` (motivated by algebraic classes on a CM
  factor `Z`). -/
  cmHodgeAlg : ∀ d, Submodule ℚ (H_Y d)
  hCMAlg : ∀ d, cmHodgeAlg d ≤ AlgY d
  /-- Supplied family of `ℚ`-linear maps `nonCMInvMap q ι` indexed by `nonCMIdx q`, with
  `hAltToLefschetz` sending each noncrossing pairing tensor `P.altTensor` to a left-associated
  `q`-fold `gradedCupFold` starting from the designated seed `unitH0 ∈ AlgY 0` and successively
  multiplying `q` elements of `deg2Lefschetz` (at `q = 0` the fold is `unitH0`; no unit law,
  associativity, `SL_2`-equivariance, or geometric realization follows; separate from the labeled
  algebra argument in `LabeledCopyDescentContext`). -/
  nonCMIdx : ℕ → Type
  nonCMInvMap : ∀ q : ℕ, nonCMIdx q → ((Fin (2 * q) → Fin 2) → ℚ) →ₗ[ℚ] H_Y (2 * q)
  hAltToLefschetz : ∀ (q : ℕ) (ι : nonCMIdx q) (P : NoncrossingPairing q),
    ∃ ys : Fin q → H_Y 2, (∀ i, ys i ∈ deg2Lefschetz) ∧
      nonCMInvMap q ι P.altTensor =
        (show 0 + 2 * q = 2 * q by omega) ▸ gradedCupFold cupProd 0 q ys unitH0
  /-- Supplied family of submodules `kunnethTerm : Fin (2 * j + 1) → Submodule ℚ (H_Y (2 * j))`
  whose supremum is `⊤` (`hKunnethSpan`; distinct pieces may overlap, and Kunneth direct-sum /
  bidegree interpretations are external). -/
  kunnethTerm : Fin (2 * j + 1) → Submodule ℚ (H_Y (2 * j))
  hKunnethSpan : (⨆ a : Fin (2 * j + 1), kunnethTerm a) = ⊤
  hCentralSL2Fix : ∀ (a : Fin (2 * j + 1)) (v : H_Y (2 * j)), v ∈ kunnethTerm a →
    ((-1 : ℚ) ^ (a : ℕ)) • v = v
  /-- Supplied even-piece spanning input: each even-index submodule `kunnethTerm ⟨2 * p, hp⟩`
  (within the possibly overlapping spanning family) is contained in the span of multi-factor
  `gradedCupMulti` products of `nonCMInvMap` images of `sl2TensorInvSubspace (qs i)` with seeds
  in `cmHodgeAlg (2 * (j - p))` (inside Lean, spanning of `sl2TensorInvSubspace (qs i)` by
  noncrossing pairwise alternating 2-tensors is proved and mapped to `deg2Lefschetz` products via
  `hAltToLefschetz`; direct-sum, bidegree, independence, and geometric interpretations are external). -/
  hEvenKunnethCup : ∀ (p : ℕ) (hp : 2 * p < 2 * j + 1),
    kunnethTerm ⟨2 * p, hp⟩ ≤
      Submodule.span ℚ
        {v : H_Y (2 * j) | ∃ (r : ℕ) (qs : Fin r → ℕ)
          (hDeg : gradedCupDeg (2 * (j - p)) r qs = 2 * j)
          (ι : ∀ i : Fin r, nonCMIdx (qs i))
          (xs : ∀ i : Fin r, H_Y (2 * qs i))
          (z : H_Y (2 * (j - p))),
          (∀ i : Fin r, 2 * qs i < 2 * j + 1) ∧
          (∀ i : Fin r, xs i ∈ (sl2TensorInvSubspace (qs i)).map (nonCMInvMap (qs i) (ι i))) ∧
          z ∈ cmHodgeAlg (2 * (j - p)) ∧
          v = hDeg ▸ gradedCupMulti cupProd (2 * (j - p)) r qs xs z}
  hAlgStable : ∀ g : G, ∀ v ∈ (AlgY (2 * j)).map pull, act g v ∈ (AlgY (2 * j)).map pull

attribute [instance] IsogenyGaloisDescentContext.instGroupG
attribute [instance] IsogenyGaloisDescentContext.instFintypeG
attribute [instance] IsogenyGaloisDescentContext.instAddHY
attribute [instance] IsogenyGaloisDescentContext.instModHY
attribute [instance] IsogenyGaloisDescentContext.instFinHY
attribute [instance] IsogenyGaloisDescentContext.instAddX
attribute [instance] IsogenyGaloisDescentContext.instModX
attribute [instance] IsogenyGaloisDescentContext.instFinX

abbrev IsogenyGaloisDescentContext.V_Y (C : IsogenyGaloisDescentContext) : Type :=
  C.H_Y (2 * C.j)

abbrev IsogenyGaloisDescentContext.AlgY_top (C : IsogenyGaloisDescentContext) :
    Submodule ℚ C.V_Y :=
  C.AlgY (2 * C.j)

noncomputable def IsogenyGaloisDescentContext.galoisAvg
    (C : IsogenyGaloisDescentContext) (v : C.V_X) : C.V_X :=
  ((Fintype.card C.G : ℚ)⁻¹) • ∑ g : C.G, C.act g v

noncomputable def IsogenyGaloisDescentContext.galoisAvgLinear
    (C : IsogenyGaloisDescentContext) : C.V_X →ₗ[ℚ] C.V_X where
  toFun := C.galoisAvg
  map_add' u v := by
    unfold IsogenyGaloisDescentContext.galoisAvg
    simp [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' r v := by
    unfold IsogenyGaloisDescentContext.galoisAvg
    simp only [map_smul, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

def IsogenyGaloisDescentContext.tateSubspace (C : IsogenyGaloisDescentContext) :
    Submodule ℚ C.V_X where
  carrier := {v : C.V_X | ∀ g : C.G, C.act g v = v}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero (C.act g)
  smul_mem' r _ ha g := by rw [map_smul, ha g]

def IsogenyGaloisDescentContext.rationalCycleSubspace (C : IsogenyGaloisDescentContext) :
    Submodule ℚ C.V_X :=
  (C.AlgY_top.map C.pull) ⊓ C.tateSubspace

/-! ### Section 4: Separated Gal(P'/F) -> Gal(P/F) Artin inflation (Remark 4.2) and Lemma 4.3 -/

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

attribute [instance] PairRepresentationData.instDecQuadTwist
attribute [instance] PairRepresentationData.instGroupGalP
attribute [instance] PairRepresentationData.instFintypeGalP
attribute [instance] PairRepresentationData.instGroupGalP'
attribute [instance] PairRepresentationData.instFintypeGalP'
attribute [instance] PairRepresentationData.instAddTau
attribute [instance] PairRepresentationData.instModTau
attribute [instance] PairRepresentationData.instFinTau

def PairRepresentationData.τ (P : PairRepresentationData) (g : P.GalP') :
    P.V_tau →ₗ[ℂ] P.V_tau :=
  P.τ_P (P.resP g)

def PairRepresentationData.tauFixedSubspace (P : PairRepresentationData) :
    Submodule ℂ P.V_tau where
  carrier := {v : P.V_tau | ∀ g : P.GalP, P.τ_P g v = v}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero (P.τ_P g)
  smul_mem' r _ ha g := by rw [map_smul, ha g]

def PairRepresentationData.twistHomSubspace (P : PairRepresentationData) :
    Submodule ℂ P.V_tau where
  carrier := {v : P.V_tau | ∀ g : P.GalP', P.τ g v = (((P.δ g : ℤ) ^ P.scope.m : ℤ) : ℂ) • v}
  add_mem' ha hb g := by rw [map_add, ha g, hb g, smul_add]
  zero_mem' g := by rw [map_zero, smul_zero]
  smul_mem' r _ ha g := by rw [map_smul, ha g, smul_comm]

noncomputable def PairRepresentationData.tauFixedDim (P : PairRepresentationData) : ℕ :=
  Module.finrank ℂ P.tauFixedSubspace

noncomputable def PairRepresentationData.twistHomDim (P : PairRepresentationData) : ℕ :=
  Module.finrank ℂ P.twistHomSubspace

def PairRepresentationData.connectedPairingDim (P : PairRepresentationData) : ℕ :=
  if P.scope.m = P.scope.n ∧ (P.scope.m = 0 ∨ P.isQuadTwist) then 1 else 0

noncomputable def PairRepresentationData.invariantDim (P : PairRepresentationData) : ℕ :=
  P.connectedPairingDim * P.twistHomDim

noncomputable def remark42Formula (P : PairRepresentationData) : ℕ :=
  if P.scope.m = 0 ∧ P.scope.n = 0 then P.tauFixedDim
  else if P.scope.m = P.scope.n ∧ 0 < P.scope.m ∧ P.isQuadTwist then P.twistHomDim
  else 0

structure SimultaneousAutomorphyContext where
  scope : CompletedPairScope
  FieldId : Type
  subField : FieldId → FieldId → Prop
  hSubRefl : ∀ K, subField K K
  hSubTrans : ∀ {A B C}, subField A B → subField B C → subField A C
  sigOf : FieldId → FieldSignature
  isGaloisOverQ : FieldId → Prop
  fieldF : FieldId
  fieldP : FieldId
  fieldY : FieldId
  fieldH' : FieldId
  hSigF : sigOf fieldF = scope.baseSignature
  hSigP : sigOf fieldP = scope.twistSignature
  hFP : subField fieldF fieldP
  hPY : subField fieldP fieldY
  hYH' : subField fieldY fieldH'
  hYCM : sigOf fieldY = .cm
  hH'CM : sigOf fieldH' = .cm
  hH'Galois : isGaloisOverQ fieldH'
  p₁ : ℕ
  p₂ : ℕ
  hp₁_prime : Nat.Prime p₁
  hp₂_prime : Nat.Prime p₂
  hp_distinct : p₁ ≠ p₂
  unramifiedIn : ℕ → FieldId → Prop
  splitsInB : ℕ → Prop
  splitsInBNor : ℕ → Prop
  hUnramY₁ : unramifiedIn p₁ fieldY
  hUnramY₂ : unramifiedIn p₂ fieldY
  hSplit₁ : splitsInB p₁
  hSplit₂ : splitsInB p₂
  hSplitToNormal : ∀ p, Nat.Prime p → splitsInB p → splitsInBNor p
  hUnramUpstairs : ∀ p, unramifiedIn p fieldY → splitsInBNor p → unramifiedIn p fieldH'
  solvableDepth : FieldId → ℕ
  isSolvableBelow : FieldId → Prop
  hH'Solvable : isSolvableBelow fieldH'
  hasCuspidalRealization : FieldId → Prop
  hTopAutomorphy :
    sigOf fieldH' = .cm →
    Nat.Prime p₁ → Nat.Prime p₂ → p₁ ≠ p₂ →
    unramifiedIn p₁ fieldH' → unramifiedIn p₂ fieldH' →
    splitsInBNor p₁ → splitsInBNor p₂ →
    hasCuspidalRealization fieldH'
  chainAt : ∀ K, subField fieldF K → subField K fieldH' → isSolvableBelow K →
    (Fin (solvableDepth K + 1) → FieldId)
  hChainStart : ∀ K hFK hKH hSolv, chainAt K hFK hKH hSolv ⟨0, Nat.zero_lt_succ _⟩ = fieldH'
  hChainEnd : ∀ K hFK hKH hSolv,
    chainAt K hFK hKH hSolv ⟨solvableDepth K, Nat.lt_succ_self _⟩ = K
  hCyclicStep : ∀ K hFK hKH hSolv (idx : ℕ) (hIdx : idx < solvableDepth K),
    hasCuspidalRealization (chainAt K hFK hKH hSolv ⟨idx, Nat.lt_succ_of_lt hIdx⟩) →
    hasCuspidalRealization (chainAt K hFK hKH hSolv ⟨idx + 1, Nat.succ_lt_succ hIdx⟩)

end RMSatoTate.Defs
