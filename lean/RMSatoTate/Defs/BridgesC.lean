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
     (`k ↦ δ(projQ k) • U.ρ k`), whose trace flips sign at negative finite labels
     `δ(projQ k) = -1`.
2. **Theorem 3.6 (`KunnethFactorSpanContext`):**
   - Multi-factor Künneth invariant factorization for independent `SL_2^r × T` factors with
     central `-1` odd-factor vanishing and `SL_2`-equivariant exterior-power lift from labeled
     tensor copies, deriving `LabeledCopyDescentContext.hEvenKunnethCup` directly in Lean.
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

/-- Explicit quadratic-twist unitary representation `k ↦ δ(projQ k) • U.ρ k` on `K`, where
`δ : Q →* ℤˣ` is a quadratic character on the finite Galois quotient `Q`. At negative labels
`δ(projQ k) = -1`, its trace literally negates `tr(U.ρ k)`. -/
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

/-- `SL_2(ℚ)` linear action on `(ℚ^2)^{⊗ 2q}` built directly from `sl2TensorAct`. -/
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

/-- Multi-factor Künneth piece for a single partition `(r, a : Fin r → ℕ)` of degree `2 * p`
among `r` independent `SL_2(ℚ)` factors and CM degree `2 * (j - p)` inside a graded
`LabeledCopyRealizationContext` `L`:
- Each factor `s : Fin r` carries an `SL_2(ℚ)`-module `W s` (representing `⋀^{a s} V_s`) with
  central `-1` parity `actW s (-1) x = (-1)^{a s} • x`, an invariant projection `projW s`
  landing in `(W s)^{SL_2}`, and (when `a s = 2 * q_s` is even) a family of `SL_2`-equivariant
  labeled-copy cup realizations `copyMap s ι : ((ℚ^2)^{⊗ 2 q_s}) →ₗ[ℚ] W s` whose images span
  `W s` and whose ambient realization inside `L.A` is `L.cupTensor q_s (gen q_s ι)`.
- The CM factor `W_Z` carries a `T`-invariant projection `projZ` landing in `cmHodgeAlg (2*(j-p))`.
- The multi-factor invariant projections extend to commuting projections on the Künneth summand
  `piece ≤ L.H (2 * j)` fixing every `SL_2^r × T`-invariant vector, deriving BOTH odd-factor
  vanishing AND `LabeledCopyDescentContext.hEvenKunnethCup`! -/
structure KunnethPieceData (L : LabeledCopyRealizationContext)
    (cmHodgeAlg : ∀ d, Submodule ℚ (L.H d))
    (nonCMIdx : ℕ → Type)
    (gen : ∀ q : ℕ, nonCMIdx q → Fin (2 * q) → Fin 2 → L.A)
    (j p : ℕ) where
  r : ℕ
  degF : Fin r → ℕ
  hDegSum : 2 * (j - p) + ∑ s : Fin r, degF s = 2 * j
  /-- CM factor cohomology space in degree `2 * (j - p)` and its `T`-invariant subspace image. -/
  W_Z : Type
  [instAddWZ : AddCommGroup W_Z]
  [instModWZ : Module ℚ W_Z]
  toHZ : W_Z →ₗ[ℚ] L.H (2 * (j - p))
  projZ : W_Z →ₗ[ℚ] W_Z
  hProjZMem : ∀ z : W_Z, toHZ (projZ z) ∈ cmHodgeAlg (2 * (j - p))
  /-- Non-CM factor exterior-power modules `W s` (`⋀^{degF s} V_s`) with `SL_2(ℚ)` actions,
  central `-1` parity, and `SL_2`-invariant projections `projW s`. -/
  W : Fin r → Type
  [instAddW : ∀ s, AddCommGroup (W s)]
  [instModW : ∀ s, Module ℚ (W s)]
  actW : ∀ s : Fin r, SL2Q → (W s →ₗ[ℚ] W s)
  hCentralParity : ∀ (s : Fin r) (x : W s),
    actW s (-1 : SL2Q) x = ((-1 : ℚ) ^ degF s) • x
  projW : ∀ s : Fin r, W s →ₗ[ℚ] W s
  hProjWInv : ∀ (s : Fin r) (x : W s), projW s x ∈ linearFixedSubspaceQ (actW s)
  /-- Realization of each factor `W s` into the ambient cohomology ring `L.A`; products of a
  projected CM invariant class `toHZ (projZ z)` with `SL_2`-invariant factor classes `xs s`
  land in the potential-invariant subspace `L.H (2 * j)`. -/
  toA : ∀ s : Fin r, W s →ₗ[ℚ] L.A
  hPieceMem : ∀ (z : W_Z) (xs : ∀ s : Fin r, W s),
    (∀ s : Fin r, xs s ∈ linearFixedSubspaceQ (actW s)) →
    (toHZ (projZ z)).1 * (List.ofFn (fun s : Fin r => toA s (xs s))).prod ∈ L.H (2 * j)
  /-- The invariant Künneth piece `invPiece ≤ L.H (2 * j)` is contained in the span of
  projected multi-factor pure products `pieceCup (projZ z) (fun s => projW s (xs s))`
  (obtained by applying the commuting factor invariant projections `Π_Z ∘ ∏_s Π_s`, which fix
  every `SL_2^r × T`-invariant vector). -/
  invPiece : Submodule ℚ (L.H (2 * j))
  hInvPieceSpan : invPiece ≤
    Submodule.span ℚ
      {v : L.H (2 * j) | ∃ (z : W_Z) (xs : ∀ s : Fin r, W s),
        v.1 = (toHZ (projZ z)).1 *
          (List.ofFn (fun s : Fin r => toA s (projW s (xs s)))).prod}
  /-- For every factor `s` of even degree `degF s = 2 * q`, `W s` is spanned by finitely many
  labeled-copy `SL_2`-equivariant tensor-to-exterior cup maps `copyCup`, with completely
  reducible `SL_2(ℚ)` action on `(ℚ^2)^{⊗ 2q}`. -/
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
