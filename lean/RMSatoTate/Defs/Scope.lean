-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Nat.Notation

/-!
# Arithmetic Scope and Restriction Predicates

Encodes the exact arithmetic hypotheses and explicit scope boundaries of the paper:
- `FieldSignature` and `IsTotallyRealOrCM` for number-field signatures.
- `RealMultiplicationFactor` for an abelian variety over `F` with self-adjoint real
  multiplication by a totally real field `E` of degree equal to its dimension.
- `MarkedFamilyScope` for Sections 2--3, carrying field identities `baseFieldId`,
  `extFieldId` and signatures, where the base field `F` is totally real or CM (unrestricted
  in Section 2) and the observation extension `D / F` is an arbitrary finite extension
  (possibly of mixed signature).
- `CompletedPairScope` for Section 4 (Theorem 4.1), which strictly enforces:
  1. base field `F` totally real or CM;
  2. finite Galois Artin-twist field `P / F` totally real or CM (no arbitrary mixed-signature
     extensions);
  3. geometric data required ONLY for positive symmetric exponents `m > 0` or `n > 0`, with
     `End^0_F(A_i) = End^0_{Fbar}(A_i) = E_i` on every factor used (`m = 0` or `n = 0` needs
     no variety, and `m = n = 0` permits any complex Artin representation of `Gal(P / F)`);
  4. pairwise symmetric powers `Sym^m R_1 ⊗ Sym^n R_2 ⊗ τ` (no unrestricted many-factor
     products).
-/

@[expose] public section

namespace RMSatoTate.Defs

/-- Signature class of a number field. -/
inductive FieldSignature where
  | totallyReal
  | cm
  | mixedSignature
  deriving DecidableEq, Repr

/-- A number field is totally real or CM. -/
def IsTotallyRealOrCM (s : FieldSignature) : Prop :=
  s = .totallyReal ∨ s = .cm

/-- Metadata for a single abelian variety `A / F` with self-adjoint real multiplication
by a totally real field `E` of degree equal to `dim A`. -/
structure RealMultiplicationFactor where
  /-- Dimension of the abelian variety `A` (equals `[E : Q]`). -/
  dim : ℕ
  /-- Positivity of the dimension. -/
  hDimPos : 1 ≤ dim
  /-- Dimension over `E` of the geometric centralizer `B = End^0_E(A_{Fbar})`. -/
  centralizerDimOverE : ℕ
  /-- Geometric endomorphism algebra equals the given real field:
  `End^0_F(A) = End^0_{Fbar}(A) = E` (implies `centralizerDimOverE = 1`). -/
  geomEndEqRealField : Prop
  hGeomEndDim : geomEndEqRealField → centralizerDimOverE = 1

/-- Scope of Section 3: a finite family of marked RM abelian varieties over a totally real
or CM base field `F` (identified by `baseFieldId`), observed over an arbitrary finite
extension `D / F` (identified by `extFieldId`, whose signature `extSignature` is
unrestricted and may be mixed). -/
structure MarkedFamilyScope where
  baseFieldId : ℕ
  baseSignature : FieldSignature
  hBase : IsTotallyRealOrCM baseSignature
  extFieldId : ℕ
  extSignature : FieldSignature
  factors : List RealMultiplicationFactor

/-- Exact scope of Section 4 (Theorem 4.1): over a totally real or CM base field `F`
(identified by `baseFieldId`), pairwise symmetric exponents `(m, n)`, optional RM factors
required only for positive exponents (with geometric endomorphism algebra equal to their
given real fields), and a finite Galois Artin twist through a totally real or CM extension
`P / F` (identified by `twistFieldId`). -/
structure CompletedPairScope where
  baseFieldId : ℕ
  baseSignature : FieldSignature
  hBase : IsTotallyRealOrCM baseSignature
  twistFieldId : ℕ
  twistSignature : FieldSignature
  hTwist : IsTotallyRealOrCM twistSignature
  m : ℕ
  n : ℕ
  factor₁ : Option RealMultiplicationFactor
  factor₂ : Option RealMultiplicationFactor
  hFactor₁ : 0 < m → ∃ A₁, factor₁ = some A₁ ∧ A₁.geomEndEqRealField
  hFactor₂ : 0 < n → ∃ A₂, factor₂ = some A₂ ∧ A₂.geomEndEqRealField

/-- Arithmetic weight `w = m + n` of `Sym^m R_1 ⊗ Sym^n R_2 ⊗ τ`. -/
def CompletedPairScope.weight (S : CompletedPairScope) : ℕ :=
  S.m + S.n

end RMSatoTate.Defs
