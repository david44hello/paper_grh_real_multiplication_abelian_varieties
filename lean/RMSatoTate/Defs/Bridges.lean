-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import RMSatoTate.Defs.Analytic
public import RMSatoTate.Defs.Applications
public import RMSatoTate.Defs.Core
public import RMSatoTate.Defs.Scope

/-!
# Arithmetic Bridge Contexts for Sections 3 and 4

This module formalizes the arithmetic bridge structures connecting the geometric and
representation-theoretic inputs of Sections 3 and 4 directly to the main theorem contexts:

1. **Lemma 3.1 (`HodgeRMPlaneContext`):** Abstract real-multiplication plane classification for a
   group representation `ρ : Γ_geom →* M_2(E)` over a field `E` admitting at least one real
   embedding (`Nonempty (E →+* ℝ)`), with conjugate linearly independent vectors `hodgeVec σ`,
   `star (hodgeVec σ)`, commutant line preservation, and complete reducibility at every real
   embedding `σ : E →+* ℝ` (geometric monodromy, Mumford–Tate, Hodge-structure, and number-field
   interpretations are external). Derives invertibility of every nonzero commutant element,
   commutativity, `1 ≤ dim_E D ≤ 2`, scalar-extended centralizer triviality + absolute
   irreducibility when `dim_E D = 1`, and a quadratic extension `D = E[δ]` (`δ² = d₀` with
   `σ d₀ < 0` at every real embedding `σ`) with one common sign character `ε : Γ_F →* ℤˣ` across
   all real embeddings when `dim_E D = 2`; together with the additional theorem premises `hDimEq`
   and `hConnectedReductiveSL2`, constructs `RMPlaneDichotomyInput`.
2. **Lemma 3.2 (`TraceSquareZariskiContext`):** Regular trace-square `(tr g)^2` conjugation- and
   separately conjugation-invariant polynomial-vanishing implications on `SL_2(ℂ)` and
   `SL_2(ℂ) × SL_2(ℂ)` using explicit witnesses `sl2TraceWitness t = !![t, -1; 1, 0]` and
   `(1, sl2TraceWitness 0)`. Excludes `.finiteGroup` via `hFiniteGroup` and separates distinct
   indices `i ≠ j` in both matrix families, ruling out `IsProjectiveLinkSet` between distinct
   indices on both `±` components.
3. **Remark 4.2 & Theorem 4.1 (`PairRepresentationData`, `BrauerLocalEulerEpsilonContext`):**
   - Explicit symmetric alternating pairing tensor `symAltPair m` on `Sym^m(ℂ²) ⊗ Sym^m(ℂ²)`
     transforming under `(R₁(γ), δ(q γ) R₁(γ))` by `(det R₁(γ))^m δ(q γ)^m`, with Tate-twist
     `(det R₁(γ))^{-m}` cancelling `(det R₁(γ))^m` identically. Surjectivity `hqSurj` allows
     identification of `PairingLineGeomInvSubspace P q R₁` with `P.twistHomSubspace`.
     The explicit theorem argument `hDetNe` also follows from the homomorphism law for `R₁`.
   - Local Brauer coset-sum character identity from `brauer.hBrauerChar`, proving the exact
     signed local and finite-set Euler-factor products on `Re u > 1` (original and dual), shifted
     global matches given supplied convergence along `exhaust`, and the global epsilon equality
     `∏_{v ∈ S_places} eps_target_loc v u = B.ε u` given supplied `hGlobalConstProd`,
     `hLocalEpsInd`, and `hFactorEpsProd`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace RMSatoTate.Defs

/-! ### Bridge A1: Lemma 3.1 Hodge Real-Multiplication Plane Classification -/

/-- `E`-centralizer of a 2-dimensional `E`-linear representation `ρ : Γ →* M_2(E)` inside
`M_2(E)`. -/
def rmCommSubalgebra {E Γ : Type*} [Field E] [Group Γ]
    (ρ : Γ →* Matrix (Fin 2) (Fin 2) E) : Subalgebra E (Matrix (Fin 2) (Fin 2) E) where
  carrier := {M | ∀ g : Γ, M * ρ g = ρ g * M}
  mul_mem' {A B} hA hB g := by
    calc
      (A * B) * ρ g = A * (B * ρ g) := Matrix.mul_assoc A B (ρ g)
      _ = A * (ρ g * B) := by rw [hB g]
      _ = (A * ρ g) * B := (Matrix.mul_assoc A (ρ g) B).symm
      _ = (ρ g * A) * B := by rw [hA g]
      _ = ρ g * (A * B) := Matrix.mul_assoc (ρ g) A B
  one_mem' g := by rw [Matrix.one_mul, Matrix.mul_one]
  add_mem' {A B} hA hB g := by
    rw [Matrix.add_mul, Matrix.mul_add, hA g, hB g]
  zero_mem' g := by rw [Matrix.zero_mul, Matrix.mul_zero]
  algebraMap_mem' a g := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]

/-- Complex scalar extension of a `2 × 2` matrix over `E` along a real embedding `σ : E →+* ℝ`. -/
def rmMatExt {E : Type*} [Field E] (σ : E →+* ℝ) (M : Matrix (Fin 2) (Fin 2) E) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  M.map (Complex.ofRealHom.comp σ)

/-- Abstract real-multiplication plane context for Lemma 3.1 (geometric monodromy, Mumford–Tate
group, and Hodge-structure realizations are external interpretations):
- `E` is a field admitting at least one real embedding (`Nonempty (E →+* ℝ)`).
- `ρ : Γ_geom →* M_2(E)` is an abstract group representation on `E^2` (no density or
  infinite-image law is required by this record), completely reducible after scalar extension
  along every real embedding `σ : E →+* ℝ` (`hReductive`).
- At every real embedding `σ : E →+* ℝ`, `hodgeVec σ` and `star (hodgeVec σ)` are linearly
  independent over `ℂ` (`hHodgeSplit`), and every element of the `E`-centralizer
  `D = rmCommSubalgebra ρ` preserves the line `ℂ · hodgeVec σ` (`hCommPreservesHodge`).
- `Γ_F` acts on `D = rmCommSubalgebra ρ` by `E`-algebra automorphisms (`galAct`). -/
structure HodgeRMPlaneContext where
  E : Type
  [instFieldE : Field E]
  hRealEmb : Nonempty (E →+* ℝ)
  Γ_geom : Type
  [instGroupGeom : Group Γ_geom]
  ρ : Γ_geom →* Matrix (Fin 2) (Fin 2) E
  hodgeVec : (E →+* ℝ) → (Fin 2 → ℂ)
  hHodgeSplit : ∀ σ : E →+* ℝ, LinearIndependent ℂ ![hodgeVec σ, star (hodgeVec σ)]
  hCommPreservesHodge : ∀ (σ : E →+* ℝ) (M : Matrix (Fin 2) (Fin 2) E),
    M ∈ rmCommSubalgebra ρ → ∃ lam : ℂ, rmMatExt σ M *ᵥ hodgeVec σ = lam • hodgeVec σ
  hReductive : ∀ (σ : E →+* ℝ) (W : Submodule ℂ (Fin 2 → ℂ)),
    (∀ g : Γ_geom, ∀ v ∈ W, rmMatExt σ (ρ g) *ᵥ v ∈ W) →
    ∃ W' : Submodule ℂ (Fin 2 → ℂ),
      (∀ g : Γ_geom, ∀ v ∈ W', rmMatExt σ (ρ g) *ᵥ v ∈ W') ∧ IsCompl W W'
  Γ_F : Type
  [instGroupF : Group Γ_F]
  galAct : Γ_F → (rmCommSubalgebra ρ ≃ₐ[E] rmCommSubalgebra ρ)
  hGalActOne : ∀ x, galAct 1 x = x
  hGalActMul : ∀ g h x, galAct (g * h) x = galAct g (galAct h x)

attribute [instance] HodgeRMPlaneContext.instFieldE
attribute [instance] HodgeRMPlaneContext.instGroupGeom
attribute [instance] HodgeRMPlaneContext.instGroupF

/-- Absolute irreducibility of `ρ_σ` at every real embedding `σ : E →+* ℝ`. -/
def HodgeRMPlaneContext.IsAbsIrredAtAllEmb (H : HodgeRMPlaneContext) : Prop :=
  ∀ (σ : H.E →+* ℝ) (W : Submodule ℂ (Fin 2 → ℂ)),
    (∀ g : H.Γ_geom, ∀ v ∈ W, rmMatExt σ (H.ρ g) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

/-- The `(1,0)`-eigenvalue of `x ∈ rmCommSubalgebra H.ρ` at real embedding `σ : H.E →+* ℝ`. -/
noncomputable def HodgeRMPlaneContext.hodgeEig (H : HodgeRMPlaneContext)
    (σ : H.E →+* ℝ) (x : rmCommSubalgebra H.ρ) : ℂ :=
  Classical.choose (H.hCommPreservesHodge σ x.1 x.2)

/-- Quadratic centralizer `D = E[δ]` with `δ² = d₀` (`σ d₀ < 0` at every real embedding `σ`)
and one common sign character `ε : Γ_F →* ℤˣ` acting uniformly at ALL real embeddings
`σ : E →+* ℝ` (specializes to a totally imaginary quadratic CM field when `E` is a totally real
number field; that number-field specialization is external). -/
def HodgeRMPlaneContext.IsTotallyImagCMWithCommonSign (H : HodgeRMPlaneContext) : Prop :=
  ∃ (δ : rmCommSubalgebra H.ρ) (d₀ : H.E) (ε : H.Γ_F →* ℤˣ),
    (∀ σ : H.E →+* ℝ, σ d₀ < 0) ∧
    δ ^ 2 = algebraMap H.E (rmCommSubalgebra H.ρ) d₀ ∧
    (∀ x : rmCommSubalgebra H.ρ, ∃ a b : H.E,
      x = algebraMap H.E (rmCommSubalgebra H.ρ) a +
          algebraMap H.E (rmCommSubalgebra H.ρ) b * δ) ∧
    (∀ (g : H.Γ_F) (σ : H.E →+* ℝ) (x : rmCommSubalgebra H.ρ),
      H.hodgeEig σ (H.galAct g x) =
        if ε g = 1 then H.hodgeEig σ x else star (H.hodgeEig σ x))

/-! ### Bridge A2: Lemma 3.2 Regular Trace-Square Zariski-Density Eliminations -/

/-- Explicit `SL_2(ℂ)` witness matrix `!![t, -1; 1, 0]` having `det = 1` and `trace = t`. -/
def sl2TraceWitness (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![t, -1; 1, 0]

/-- Evaluate a 4-variable polynomial in matrix entries at `A : Matrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def evalMat (p : MvPolynomial (Fin 2 × Fin 2) ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  MvPolynomial.eval (fun ij => A ij.1 ij.2) p

/-- Evaluate an 8-variable polynomial in paired matrix entries at `(A₁, A₂)`. -/
noncomputable def evalMatPair (p : MvPolynomial (Fin 2 × Fin 2 ⊕ Fin 2 × Fin 2) ℂ)
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  MvPolynomial.eval (Sum.elim (fun ij => A₁ ij.1 ij.2) (fun ij => A₂ ij.1 ij.2)) p

/-- Predicate asserting that every 4-variable polynomial in matrix entries vanishing on `R`
vanishes on all of `SL_2(ℂ)` (the ambient Zariski closure of `R` contains `SL_2(ℂ)`; `R` is not
required to lie inside `SL_2(ℂ)`). -/
def IsZariskiDenseInSL2 (R : Set (Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  ∀ p : MvPolynomial (Fin 2 × Fin 2) ℂ,
    (∀ g ∈ R, evalMat p g = 0) → ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 → evalMat p A = 0

/-- Predicate asserting that every 8-variable polynomial in paired matrix entries vanishing on
`R₂` vanishes on all of `SL_2(ℂ) × SL_2(ℂ)` (the ambient Zariski closure of `R₂` contains
`SL_2(ℂ) × SL_2(ℂ)`; neither coordinate of `R₂` is required to lie in `SL_2(ℂ)`). -/
def IsZariskiDenseInSL2Prod (R₂ : Set (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)) :
    Prop :=
  ∀ p : MvPolynomial (Fin 2 × Fin 2 ⊕ Fin 2 × Fin 2) ℂ,
    (∀ g ∈ R₂, evalMatPair p g.1 g.2 = 0) →
    ∀ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ, A₁.det = 1 → A₂.det = 1 → evalMatPair p A₁ A₂ = 0

/-- Two `2 × 2` complex matrices are projectively conjugate via `u` (with inverse `uInv`) on
either sign component `±`: `g₂ = ε • (u * g₁ * uInv)` for some `ε ∈ {±1}`. -/
def IsProjectiveLinkSet (R₂ : Set (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  ∃ u uInv : Matrix (Fin 2) (Fin 2) ℂ, u * uInv = 1 ∧
    ∀ g ∈ R₂, ∃ ε : ℤˣ, g.2 = ((ε : ℤ) : ℂ) • (u * g.1 * uInv)

/-- Regular conjugation-invariant trace-square polynomial-vanishing context for Lemma 3.2:
- `Sample` is a supplied index type carrying two matrix families `algRet i s` and
  `measRet i s ∈ measGroup i`, linked for each same index `i` by the squared-trace identity
  `hMeasAlgTraceSq : (tr (measRet i s))^2 = (tr (algRet i s))^2` (no place map, ramification
  predicate, Frobenius construction, group structure on `measGroup i`, or `det = 1` membership law
  is enforced by this record; unramified-place Frobenius returns are external).
- Polynomial vanishing is assumed ONLY for conjugation-invariant regular polynomials (so even
  choosing a single diagonal or triangular representative per conjugacy class suffices).
- By contradiction from the conditional `hFiniteGroup : cls i = .finiteGroup → (measGroup i).Finite`,
  the shared squared-trace equality `hMeasAlgTraceSq`, and conjugation-invariant polynomial
  implication `hTraceSqDenseSL2`, derives `cls i ≠ .finiteGroup`
  (discharging `MonodromyImageAndTorusContext.hInfinite`).
- From pairwise bi-conjugation-invariant polynomial implication `hTraceSqDenseSL2Prod`, for
  `i ≠ j` exhibits a common index `s : Sample` separating `i` from `j` within each system — BOTH
  `(tr (algRet i s))^2 ≠ (tr (algRet j s))^2` AND `(tr (measRet i s))^2 ≠ (tr (measRet j s))^2`
  (while for each fixed index `i`, `(tr (measRet i s))^2 = (tr (algRet i s))^2` by `hMeasAlgTraceSq`)
  — ruling out any measured projective link across all `±` components. -/
structure TraceSquareZariskiContext where
  r : ℕ
  Sample : Type
  cls : Fin r → SU2SubgroupClass
  algRet : Fin r → Sample → Matrix (Fin 2) (Fin 2) ℂ
  measRet : Fin r → Sample → Matrix (Fin 2) (Fin 2) ℂ
  measGroup : Fin r → Set (Matrix (Fin 2) (Fin 2) ℂ)
  hMeasMem : ∀ (i : Fin r) (s : Sample), measRet i s ∈ measGroup i
  hMeasAlgTraceSq : ∀ (i : Fin r) (s : Sample),
    (Matrix.trace (measRet i s)) ^ 2 = (Matrix.trace (algRet i s)) ^ 2
  hFiniteGroup : ∀ i : Fin r, cls i = .finiteGroup → (measGroup i).Finite
  /-- Polynomial-vanishing implication from `algRet i` to `SL_2(ℂ)` for conjugation-invariant
  regular functions (`det = 1` membership of `algRet i s` is not enforced by this record). -/
  hTraceSqDenseSL2 : ∀ (i : Fin r) (p : MvPolynomial (Fin 2 × Fin 2) ℂ),
    (∀ (A u uInv : Matrix (Fin 2) (Fin 2) ℂ), u * uInv = 1 →
      evalMat p (u * A * uInv) = evalMat p A) →
    (∀ s : Sample, evalMat p (algRet i s) = 0) →
    ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 → evalMat p A = 0
  /-- Polynomial-vanishing implication from `(algRet i, algRet j)` to `SL_2(ℂ) × SL_2(ℂ)` for
  bi-conjugation-invariant regular functions (`det = 1` membership is not enforced). -/
  hTraceSqDenseSL2Prod : ∀ (i j : Fin r) (_hij : i ≠ j)
    (p : MvPolynomial (Fin 2 × Fin 2 ⊕ Fin 2 × Fin 2) ℂ),
    (∀ (A₁ A₂ u₁ u₁Inv u₂ u₂Inv : Matrix (Fin 2) (Fin 2) ℂ),
      u₁ * u₁Inv = 1 → u₂ * u₂Inv = 1 →
      evalMatPair p (u₁ * A₁ * u₁Inv) (u₂ * A₂ * u₂Inv) = evalMatPair p A₁ A₂) →
    (∀ s : Sample, evalMatPair p (algRet i s) (algRet j s) = 0) →
    ∀ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ, A₁.det = 1 → A₂.det = 1 → evalMatPair p A₁ A₂ = 0

/-! ### Bridge A3: Remark 4.2 Determinant/Tate-Twist Cancellation & Thm. 4.1 Local Brauer Product -/

/-- Complex alternating 2-form on `Fin 2`. -/
def alt2FormC (a b : Fin 2) : ℂ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

/-- Canonical symmetric alternating pairing tensor in `Sym^m(ℂ²) ⊗ Sym^m(ℂ²)` given by
`∑_{σ ∈ S_m} ∏_i alt2FormC (u (σ i)) (v i)`. -/
def symAltPair (m : ℕ) (u v : Fin m → Fin 2) : ℂ :=
  ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, alt2FormC (u (σ i)) (v i)

/-- Pullback (contravariant / bilinear-form) tensor-product action of `(A, B) ∈ M_2(ℂ) × M_2(ℂ)`
on `(ℂ²)^{⊗ m} ⊗ (ℂ²)^{⊗ m}` (input-first indices; the covariant tensor convention corresponds to
replacing `(A, B)` by `(Aᵀ, Bᵀ)`, which preserves the determinant `Aᵀ.det = A.det`). -/
def tensorPairAct (m : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (T : (Fin m → Fin 2) → (Fin m → Fin 2) → ℂ) :
    (Fin m → Fin 2) → (Fin m → Fin 2) → ℂ :=
  fun u v =>
    ∑ u' : Fin m → Fin 2, ∑ v' : Fin m → Fin 2,
      (∏ i : Fin m, A (u' i) (u i)) * (∏ j : Fin m, B (v' j) (v j)) * T u' v'

/-- Tate-twisted tensor-product action `(det A)^{-m} • (A^{⊗ m} ⊗ (c A)^{⊗ m})` on
`(ℂ²)^{⊗ m} ⊗ (ℂ²)^{⊗ m}`. -/
noncomputable def tateTwistedPairAct (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (T : (Fin m → Fin 2) → (Fin m → Fin 2) → ℂ) :
    (Fin m → Fin 2) → (Fin m → Fin 2) → ℂ :=
  ((A.det)⁻¹ ^ m) • tensorPairAct m A (c • A) T

/-- `Γ`-invariant subspace of `P.V_tau` under the pairing-line scalar twist
`(tateTwistedPairAct ... / m!) • P.τ (q γ)` for an arbitrary group `Γ`, any group homomorphism
`q : Γ →* P.GalP'` and `R₁ : Γ →* M_2(ℂ)`. The bridge theorem additionally requires
surjectivity of `q`. It takes `hDetNe` explicitly, although `R₁ γ * R₁ (γ⁻¹) = 1` already
implies that the two determinants multiply to one. -/
noncomputable def PairingLineGeomInvSubspace (P : PairRepresentationData)
    {Γ : Type*} [Group Γ] (q : Γ →* P.GalP')
    (R₁ : Γ →* Matrix (Fin 2) (Fin 2) ℂ) : Submodule ℂ P.V_tau where
  carrier := {v : P.V_tau | ∀ γ : Γ,
    (tateTwistedPairAct P.scope.m (R₁ γ) ((P.δ (q γ) : ℤ) : ℂ) (symAltPair P.scope.m)
        (fun _ => 0) (fun _ => 1) / (Nat.factorial P.scope.m : ℂ)) • P.τ (q γ) v = v}
  add_mem' ha hb γ := by rw [map_add, smul_add, ha γ, hb γ]
  zero_mem' γ := by rw [map_zero, smul_zero]
  smul_mem' r _ ha γ := by rw [map_smul, smul_comm, ha γ]

/-- Local Brauer coset-sum character for subgroup `B.subJ b` and 1D character `B.charJ b` at
`g : B.GalH'`. -/
noncomputable def brauerCosetCharSum {R : PairRepresentationData}
    {A : SimultaneousAutomorphyContext} (B : BrauerProductData R A)
    (b : Fin B.numFactors) (g : B.GalH') : ℂ :=
  letI : Fintype (B.GalH' ⧸ B.subJ b) := Fintype.ofFinite _
  ∑ y : B.GalH' ⧸ B.subJ b,
    if h : (Quotient.out y)⁻¹ * g * Quotient.out y ∈ B.subJ b then
      (B.charJ b ⟨(Quotient.out y)⁻¹ * g * Quotient.out y, h⟩ : ℂ)
    else 0

/-- Local Brauer Euler-factor and global epsilon-induction bridge context for Theorem 4.1:
- At each unramified place `v` (with Frobenius `g_v ∈ B.GalH'`), relates the signed Brauer
  product `∏_b (localFactor b u)^{d_b}` directly to `targetLocalFactor u` on `Re u > 1`
  via the `HasSum` local log-Euler series and `B.hBrauerChar` (for both original and dual).
- Across a finite place set `S_places` carrying local epsilon factors, allows local Brauer
  epsilon-induction discrepancies `c_loc v` whose global product satisfies `∏_{v ∈ S_places}
  c_loc v = 1`, proving exact global functional-equation epsilon matching
  `∏_{v ∈ S_places} eps_target_loc v u = B.ε u`. -/
structure BrauerLocalEulerEpsilonContext {R : PairRepresentationData}
    {A : SimultaneousAutomorphyContext} (B : BrauerProductData R A) where
  /-- Index type of unramified finite places where the local Euler-factor comparison holds. -/
  UnramPlace : Type
  g_v : UnramPlace → B.GalH'
  a_v : UnramPlace → ℕ → ℂ
  q_pow : UnramPlace → ℕ → ℂ → ℂ
  localLog : Fin B.numFactors → UnramPlace → ℂ → ℂ
  targetLog : UnramPlace → ℂ → ℂ
  localFactor : Fin B.numFactors → UnramPlace → ℂ → ℂ
  targetLocalFactor : UnramPlace → ℂ → ℂ
  hLocalFactorExp : ∀ b v, ∀ u ∈ HalfPlaneGt 1,
    localFactor b v u = Complex.exp (localLog b v u)
  hTargetFactorExp : ∀ v, ∀ u ∈ HalfPlaneGt 1,
    targetLocalFactor v u = Complex.exp (targetLog v u)
  hLocalLogHasSum : ∀ b v, ∀ u ∈ HalfPlaneGt 1,
    HasSum (fun m : ℕ =>
      (a_v v (m + 1) * brauerCosetCharSum B b (g_v v ^ (m + 1))) * q_pow v (m + 1) u)
      (localLog b v u)
  hTargetLogHasSum : ∀ v, ∀ u ∈ HalfPlaneGt 1,
    HasSum (fun m : ℕ =>
      (a_v v (m + 1) * LinearMap.trace ℂ R.V_tau (R.τ_P (B.resH' (g_v v ^ (m + 1))))) *
        q_pow v (m + 1) u)
      (targetLog v u)
  /-- Dual unramified local Euler-factor data (evaluated at inverse Frobenius `(g_v v)⁻¹` for
  the contragredient Artin/Brauer characters). -/
  a_v_dual : UnramPlace → ℕ → ℂ
  localLogDual : Fin B.numFactors → UnramPlace → ℂ → ℂ
  targetLogDual : UnramPlace → ℂ → ℂ
  localFactorDual : Fin B.numFactors → UnramPlace → ℂ → ℂ
  targetLocalFactorDual : UnramPlace → ℂ → ℂ
  hLocalFactorDualExp : ∀ b v, ∀ u ∈ HalfPlaneGt 1,
    localFactorDual b v u = Complex.exp (localLogDual b v u)
  hTargetFactorDualExp : ∀ v, ∀ u ∈ HalfPlaneGt 1,
    targetLocalFactorDual v u = Complex.exp (targetLogDual v u)
  hLocalLogDualHasSum : ∀ b v, ∀ u ∈ HalfPlaneGt 1,
    HasSum (fun m : ℕ =>
      (a_v_dual v (m + 1) * brauerCosetCharSum B b ((g_v v)⁻¹ ^ (m + 1))) * q_pow v (m + 1) u)
      (localLogDual b v u)
  hTargetLogDualHasSum : ∀ v, ∀ u ∈ HalfPlaneGt 1,
    HasSum (fun m : ℕ =>
      (a_v_dual v (m + 1) * LinearMap.trace ℂ R.V_tau (R.τ_P (B.resH' ((g_v v)⁻¹ ^ (m + 1))))) *
        q_pow v (m + 1) u)
      (targetLogDual v u)
  /-- Supplied sequence of finite sets `exhaust : ℕ → Finset UnramPlace` (no cofinality or
  coverage law is enforced by this record) with supplied convergence on `Re u > 1` of partial
  products to nonzero `unramProd` / `unramProdDual` and to `L_incomplete_shifted` /
  `L_incomplete_dual_shifted`, plus splitting factors `badArchFactor` / `badArchFactorDual`
  (no holomorphic-unit law on `Re u > 0` is required in this record). From these supplied
  limits, the bridge proves `B.Λ = q_loc * L_incomplete_shifted` and
  `B.Λ_dual = q_loc_dual * L_incomplete_dual_shifted` on `Re u > 1` (identifying these functions
  with `BrauerComplementTransferContext` inputs is external). -/
  exhaust : ℕ → Finset UnramPlace
  unramProd : Fin B.numFactors → ℂ → ℂ
  badArchFactor : Fin B.numFactors → ℂ → ℂ
  L_incomplete_shifted : ℂ → ℂ
  hFactorSplit : ∀ b, ∀ u ∈ HalfPlaneGt 1, B.factor b u = badArchFactor b u * unramProd b u
  hUnramProdNe : ∀ b, ∀ u ∈ HalfPlaneGt 1, unramProd b u ≠ 0
  hLocalProdTendsto : ∀ b, ∀ u ∈ HalfPlaneGt 1,
    Filter.Tendsto (fun N : ℕ => ∏ v ∈ exhaust N, localFactor b v u)
      Filter.atTop (nhds (unramProd b u))
  hTargetProdTendsto : ∀ u ∈ HalfPlaneGt 1,
    Filter.Tendsto (fun N : ℕ => ∏ v ∈ exhaust N, targetLocalFactor v u)
      Filter.atTop (nhds (L_incomplete_shifted u))
  unramProdDual : Fin B.numFactors → ℂ → ℂ
  badArchFactorDual : Fin B.numFactors → ℂ → ℂ
  L_incomplete_dual_shifted : ℂ → ℂ
  hFactorDualSplit : ∀ b, ∀ u ∈ HalfPlaneGt 1,
    B.factorDual b u = badArchFactorDual b u * unramProdDual b u
  hUnramProdDualNe : ∀ b, ∀ u ∈ HalfPlaneGt 1, unramProdDual b u ≠ 0
  hLocalProdDualTendsto : ∀ b, ∀ u ∈ HalfPlaneGt 1,
    Filter.Tendsto (fun N : ℕ => ∏ v ∈ exhaust N, localFactorDual b v u)
      Filter.atTop (nhds (unramProdDual b u))
  hTargetProdDualTendsto : ∀ u ∈ HalfPlaneGt 1,
    Filter.Tendsto (fun N : ℕ => ∏ v ∈ exhaust N, targetLocalFactorDual v u)
      Filter.atTop (nhds (L_incomplete_dual_shifted u))
  /-- Global epsilon-factor induction with local constants `c_loc v` of global product 1. -/
  Place : Type
  S_places : Finset Place
  c_loc : Place → ℂ
  hGlobalConstProd : (∏ v ∈ S_places, c_loc v) = 1
  eps_factor_loc : Fin B.numFactors → Place → ℂ → ℂ
  eps_target_loc : Place → ℂ → ℂ
  hLocalEpsInd : ∀ v ∈ S_places, ∀ u : ℂ,
    eps_target_loc v u = c_loc v * ∏ b : Fin B.numFactors, (eps_factor_loc b v u) ^ (B.d b)
  hFactorEpsProd : ∀ b : Fin B.numFactors, ∀ u : ℂ,
    B.factorEps b u = ∏ v ∈ S_places, eps_factor_loc b v u

/-- Signed product `q_loc u = ∏_b (badArchFactor b u)^{d_b}` (no holomorphic-unit law on
`Re u > 0` is enforced here; bad-place/archimedean interpretation and identification with
`BrauerComplementTransferContext.q_loc` are external). -/
noncomputable def BrauerLocalEulerEpsilonContext.q_loc {R : PairRepresentationData}
    {A : SimultaneousAutomorphyContext} {B : BrauerProductData R A}
    (L : BrauerLocalEulerEpsilonContext B) (u : ℂ) : ℂ :=
  ∏ b : Fin B.numFactors, (L.badArchFactor b u) ^ (B.d b)

/-- Dual signed product `q_loc_dual u = ∏_b (badArchFactorDual b u)^{d_b}` (no holomorphic-unit
law on `Re u > 0` is enforced here; bad-place/archimedean interpretation and identification with
`BrauerComplementTransferContext.q_loc_dual` are external). -/
noncomputable def BrauerLocalEulerEpsilonContext.q_loc_dual {R : PairRepresentationData}
    {A : SimultaneousAutomorphyContext} {B : BrauerProductData R A}
    (L : BrauerLocalEulerEpsilonContext B) (u : ℂ) : ℂ :=
  ∏ b : Fin B.numFactors, (L.badArchFactorDual b u) ^ (B.d b)

end RMSatoTate.Defs
