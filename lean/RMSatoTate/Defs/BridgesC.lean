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
public import RMSatoTate.Defs.Core
public import RMSatoTate.Defs.Scope

/-!
# Additional Section 3 Bridges (Theorems 3.5 and 3.6)

1. **Theorem 3.5 (`quadTwistRep`, `UnitaryMatrixRep.comp`):**
   - Pullback of any continuous unitary representation `U'` along ANY continuous homomorphism
     `φ : A.K →* G'` (without requiring surjectivity onto an ambient group, covering the
     normalized descended monodromy image after adjoining isogenies).
   - Explicit quadratic-twist unitary representation `quadTwistRep U δ projQ`
     (`k ↦ δ(projQ k) • U.ρ k`) for abstract groups `K`, `Q`, a homomorphism `projQ : K →* Q`,
     and `δ : Q →* ℤˣ`, whose trace flips sign at negative labels `δ(projQ k) = -1`.
2. **Theorem 3.6 (`KunnethPieceData`):**
   - Multi-factor Künneth piece record taking indexed linear-map families
     `actW s : SL2Q → (W s →ₗ[ℚ] W s)` with central `-1` parity and even-factor compatibility,
     supplied `hInvPieceSpan`, `hProjZMem`, `hProjWInv`, `hPieceMem`, `hTensorCR`, and
     `SL_2`-equivariant labeled-copy surjection hypotheses `hEvenFactorLift` (torus action,
     commuting-projection, and exterior-power interpretations are external), proving odd-factor
     vanishing and the `hEvenKunnethCup` span inclusion for a supplied piece `P.invPiece`
     (assembling each `kunnethTerm` from supplied pieces is external).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace RMSatoTate.Defs

/-! ### Bridge C1: Theorem 3.5 Pullback and Quadratic-Twist Unitary Representations -/

/-- Pullback of a unitary matrix representation `U' : UnitaryMatrixRep G' d` along any group
homomorphism `φ : K →* G'`. -/
def UnitaryMatrixRep.comp {K G' : Type*} [Group K] [Group G'] {d : ℕ}
    (U' : UnitaryMatrixRep G' d) (φ : K →* G') : UnitaryMatrixRep K d where
  ρ := U'.ρ.comp φ
  hUnitary k := U'.hUnitary (φ k)

/-- Explicit quadratic-twist unitary representation `k ↦ δ(projQ k) • U.ρ k` on `K`, for
abstract groups `K`, `Q`, a homomorphism `projQ : K →* Q`, and a character `δ : Q →* ℤˣ`. At
negative labels `δ(projQ k) = -1`, its trace literally negates `tr(U.ρ k)`. -/
def quadTwistRep {K Q : Type*} [Group K] [Group Q] {d : ℕ}
    (U : UnitaryMatrixRep K d) (δ : Q →* ℤˣ) (projQ : K →* Q) : UnitaryMatrixRep K d where
  ρ :=
    { toFun := fun k => (((δ (projQ k) : ℤ) : ℂ)) • U.ρ k
      map_one' := by simp
      map_mul' := fun k₁ k₂ => by
        rw [map_mul, map_mul, map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        push_cast
        rfl }
  hUnitary := fun k => by
    have hStar : star ((((δ (projQ k) : ℤ) : ℂ))) = (((δ (projQ k) : ℤ) : ℂ)) := by
      rcases Int.units_eq_one_or (δ (projQ k)) with h | h <;> simp [h]
    have hSq : ((((δ (projQ k) : ℤ) : ℂ))) * ((((δ (projQ k) : ℤ) : ℂ))) = 1 := by
      rcases Int.units_eq_one_or (δ (projQ k)) with h | h <;> rw [h] <;> norm_num
    change ((((δ (projQ k) : ℤ) : ℂ)) • U.ρ k) *
        ((((δ (projQ k) : ℤ) : ℂ)) • U.ρ k)ᴴ = 1
    rw [Matrix.conjTranspose_smul, hStar, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hSq, one_smul, U.hUnitary k]

/-! ### Bridge C2: Theorem 3.6 Multi-Factor Künneth Invariant Factorization & Exterior-Power Lift -/

/-- Complete reducibility of a linear `ℚ`-representation `act : G → (V →ₗ[ℚ] V)`. -/
def IsCompletelyReducibleQ {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
    (act : G → (V →ₗ[ℚ] V)) : Prop :=
  ∀ W : Submodule ℚ V, (∀ g : G, ∀ v ∈ W, act g v ∈ W) →
    ∃ W' : Submodule ℚ V, (∀ g : G, ∀ v ∈ W', act g v ∈ W') ∧ IsCompl W W'

/-- `G`-invariant subspace of a `ℚ`-linear action `act : G → (V →ₗ[ℚ] V)`. -/
def linearFixedSubspaceQ {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
    (act : G → (V →ₗ[ℚ] V)) : Submodule ℚ V where
  carrier := {v : V | ∀ g : G, act g v = v}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero (act g)
  smul_mem' r _ ha g := by rw [map_smul, ha g]

/-- Concrete `SL_2(ℚ)` group type (`{A : Matrix (Fin 2) (Fin 2) ℚ // A.det = 1}`). -/
abbrev SL2Q : Type := Matrix.SpecialLinearGroup (Fin 2) ℚ

/-- `ℚ`-linear endomorphism on `(ℚ^2)^{⊗ 2q}` built directly from `sl2TensorAct g.1`
(input-first transpose / pullback tensor operator: applying `A` after `B` equals the operator for
`B * A`; invariants are unchanged since transposition permutes `det = 1` matrices). -/
def sl2TensorActLinear (q : ℕ) (g : SL2Q) :
    ((Fin (2 * q) → Fin 2) → ℚ) →ₗ[ℚ] ((Fin (2 * q) → Fin 2) → ℚ) where
  toFun T := sl2TensorAct g.1 T
  map_add' T₁ T₂ := by
    funext w
    simp [sl2TensorAct, mul_add, Finset.sum_add_distrib]
  map_smul' r T := by
    funext w
    simp only [sl2TensorAct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring

/-- Multi-factor Künneth piece record for `(r, degF : Fin r → ℕ)` satisfying
`hDegSum : 2 * (j - p) + ∑ s, degF s = 2 * j` (with natural subtraction; only when `p ≤ j` must
`∑ s, degF s = 2 * p`) inside an abstract `ℚ`-algebra with indexed subspaces
`L : LabeledCopyRealizationContext` (distinct from a grading):
- Each factor `s : Fin r` carries a family of linear maps `actW s : SL2Q → (W s →ₗ[ℚ] W s)`
  (exterior-power identification `⋀^{degF s} V_s` is external) with central `-1` parity
  `actW s (-1) x = (-1)^{degF s} • x`, a supplied map `projW s` with image in
  `linearFixedSubspaceQ (actW s)` (`hProjWInv`; no idempotence law is required), and (when
  `degF s = 2 * q_s` is even) supplied `SL_2`-equivariant spanning maps
  `copyCup k : ((ℚ^2)^{⊗ 2 q_s}) →ₗ[ℚ] W s` in `hEvenFactorLift` whose ambient image in `L.A` is
  `L.cupTensor q_s (gen q_s (ι k))`.
- The complementary space `W_Z` carries a supplied map `projZ` with `toHZ (projZ z) ∈ cmHodgeAlg`
  (`hProjZMem`; no idempotence law is required, and any torus action or commuting-projection
  derivation is external to this record).
- Taking `hInvPieceSpan` and the image laws as inputs, the bridge proves odd-factor vanishing and
  the `hEvenKunnethCup` span inclusion for the supplied piece `P.invPiece` (identifying or
  assembling each `kunnethTerm` from such pieces is external). -/
structure KunnethPieceData (L : LabeledCopyRealizationContext)
    (cmHodgeAlg : ∀ d, Submodule ℚ (L.H d))
    (nonCMIdx : ℕ → Type)
    (gen : ∀ q : ℕ, nonCMIdx q → Fin (2 * q) → Fin 2 → L.A)
    (j p : ℕ) where
  r : ℕ
  degF : Fin r → ℕ
  hDegSum : 2 * (j - p) + ∑ s : Fin r, degF s = 2 * j
  /-- Complementary factor space in degree `2 * (j - p)` and supplied endomorphism
  `projZ : W_Z →ₗ[ℚ] W_Z` with `toHZ (projZ z) ∈ cmHodgeAlg (2 * (j - p))` (torus-invariant
  projection interpretation is external). -/
  W_Z : Type
  [instAddWZ : AddCommGroup W_Z]
  [instModWZ : Module ℚ W_Z]
  toHZ : W_Z →ₗ[ℚ] L.H (2 * (j - p))
  projZ : W_Z →ₗ[ℚ] W_Z
  hProjZMem : ∀ z : W_Z, toHZ (projZ z) ∈ cmHodgeAlg (2 * (j - p))
  /-- Factor spaces `W s` with indexed linear-map families `actW s : SL2Q → (W s →ₗ[ℚ] W s)`
  (exterior-power identification `⋀^{degF s} V_s` is external), central `-1` parity, and supplied
  maps `projW s` whose images are fixed (`projW s x ∈ linearFixedSubspaceQ (actW s)`). -/
  W : Fin r → Type
  [instAddW : ∀ s, AddCommGroup (W s)]
  [instModW : ∀ s, Module ℚ (W s)]
  actW : ∀ s : Fin r, SL2Q → (W s →ₗ[ℚ] W s)
  hCentralParity : ∀ (s : Fin r) (x : W s),
    actW s (-1 : SL2Q) x = ((-1 : ℚ) ^ degF s) • x
  projW : ∀ s : Fin r, W s →ₗ[ℚ] W s
  hProjWInv : ∀ (s : Fin r) (x : W s), projW s x ∈ linearFixedSubspaceQ (actW s)
  /-- Realization of each factor `W s` into the ambient ring `L.A`; products of `toHZ (projZ z)`
  with `SL_2`-invariant factor elements `xs s` land in `L.H (2 * j)`. -/
  toA : ∀ s : Fin r, W s →ₗ[ℚ] L.A
  hPieceMem : ∀ (z : W_Z) (xs : ∀ s : Fin r, W s),
    (∀ s : Fin r, xs s ∈ linearFixedSubspaceQ (actW s)) →
    (toHZ (projZ z)).1 * (List.ofFn (fun s : Fin r => toA s (xs s))).prod ∈ L.H (2 * j)
  /-- Supplied span premise: `invPiece ≤ L.H (2 * j)` is contained in the span of products
  `(toHZ (projZ z)).1 * ∏_s toA s (projW s (xs s))` (motivating derivation via commuting
  `SL_2^r × T` invariant projections is external to this record). -/
  invPiece : Submodule ℚ (L.H (2 * j))
  hInvPieceSpan : invPiece ≤
    Submodule.span ℚ
      {v : L.H (2 * j) | ∃ (z : W_Z) (xs : ∀ s : Fin r, W s),
        v.1 = (toHZ (projZ z)).1 *
          (List.ofFn (fun s : Fin r => toA s (projW s (xs s)))).prod}
  /-- For every factor `s` of even degree `degF s = 2 * q`, `W s` is spanned by finitely many
  labeled-copy linear maps `copyCup` commuting with `sl2TensorActLinear q` and `actW s` and
  matching `L.cupTensor`, with supplied complete-reducibility / invariant-complement law
  `hTensorCR` on the input-first transpose operator `sl2TensorActLinear q` (exterior-power
  interpretation is external). -/
  hTensorCR : ∀ q : ℕ, IsCompletelyReducibleQ (sl2TensorActLinear q)
  hEvenFactorLift : ∀ (s : Fin r) (q : ℕ), degF s = 2 * q →
    ∃ (N : ℕ) (ι : Fin N → nonCMIdx q)
      (copyCup : Fin N → (((Fin (2 * q) → Fin 2) → ℚ) →ₗ[ℚ] W s)),
      (∀ k (g : SL2Q) T, copyCup k (sl2TensorActLinear q g T) = actW s g (copyCup k T)) ∧
      (∀ k T, toA s (copyCup k T) = L.cupTensor q (gen q (ι k)) T) ∧
      (⨆ k : Fin N, LinearMap.range (copyCup k)) = ⊤

attribute [instance] KunnethPieceData.instAddWZ
attribute [instance] KunnethPieceData.instModWZ
attribute [instance] KunnethPieceData.instAddW
attribute [instance] KunnethPieceData.instModW

end RMSatoTate.Defs
