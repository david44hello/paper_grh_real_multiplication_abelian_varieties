-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Nat.Notation

/-!
# Arithmetic Scope Metadata and Restriction Predicates

Records abstract metadata and restriction predicates corresponding to the paper's arithmetic scope
(no number-field, extension, Galois, Artin-action, or abelian-variety construction is enforced by
these records; those belong to the external arithmetic specialization):
- `FieldSignature` and `IsTotallyRealOrCM` for signature tags.
- `RealMultiplicationFactor` for supplied dimension, centralizer dimension, and `geomEndEqRealField`
  predicate (with one-way implication `geomEndEqRealField → centralizerDimOverE = 1`).
- `MarkedFamilyScope` for Sections 2--3, storing natural-number identifiers `baseFieldId`,
  `extFieldId` and signature tags (`baseSignature` satisfying `IsTotallyRealOrCM`).
- `CompletedPairScope` for Section 4 (Theorem 4.1), storing natural-number identifiers
  `baseFieldId` and `twistFieldId`, signature tags satisfying `IsTotallyRealOrCM`, symmetric
  exponents `(m, n)`, and optional `RealMultiplicationFactor` entries required for positive
  exponents `m > 0` or `n > 0` with `geomEndEqRealField` (identifier distinctness, field
  extensions, finiteness, Galois/Artin actions, and actual varieties/duals are external).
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

/-- Metadata record for a single factor (motivating arithmetic specialization: an abelian variety
`A / F` with self-adjoint real multiplication by a totally real field `E` of degree `dim A`). -/
structure RealMultiplicationFactor where
  /-- Supplied positive natural number `dim` (motivating interpretation: `dim A = [E : Q]`). -/
  dim : ℕ
  /-- Positivity of `dim`. -/
  hDimPos : 1 ≤ dim
  /-- Supplied natural number `centralizerDimOverE` (motivating interpretation:
  `dim_E End^0_E(A_{Fbar})`). -/
  centralizerDimOverE : ℕ
  /-- Supplied proposition `geomEndEqRealField` with one-way consequence `centralizerDimOverE = 1`
  (motivating interpretation: `End^0_F(A) = End^0_{Fbar}(A) = E`). -/
  geomEndEqRealField : Prop
  hGeomEndDim : geomEndEqRealField → centralizerDimOverE = 1

/-- Metadata record for the Section 3 scope: stores natural-number identifiers `baseFieldId`,
`extFieldId`, signature tags (`baseSignature` satisfying `IsTotallyRealOrCM`), and a list of
`RealMultiplicationFactor` entries (extension, finiteness, and field constructions are external). -/
structure MarkedFamilyScope where
  baseFieldId : ℕ
  baseSignature : FieldSignature
  hBase : IsTotallyRealOrCM baseSignature
  extFieldId : ℕ
  extSignature : FieldSignature
  factors : List RealMultiplicationFactor

/-- Metadata record for the Section 4 (Theorem 4.1) scope: stores natural-number identifiers
`baseFieldId` and `twistFieldId` (not constrained to be distinct), signature tags satisfying
`IsTotallyRealOrCM`, symmetric exponents `(m, n)`, and optional `RealMultiplicationFactor` entries
required for positive exponents with supplied predicate `geomEndEqRealField` (no extension,
finiteness, Galois, Artin-action, or arithmetic realization law is enforced by this record). -/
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
