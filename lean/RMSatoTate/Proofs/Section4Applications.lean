-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import RMSatoTate.Defs.Analytic
public import RMSatoTate.Defs.Applications
public import RMSatoTate.Defs.Core
public import RMSatoTate.Proofs.Section3Comparison
public import RMSatoTate.Proofs.Section4Completed

/-!
# Section 4 Application Proofs (Lane A)

Proves:
- `remark_4_2_sl2_pairing_dim_application_proof`
- `theorem_4_1_brauer_complement_transfer_application_proof`
-/

public section

open Filter MeasureTheory Set
open RMSatoTate.Defs

namespace RMSatoTate.Proofs

/-! ### Remark 4.2 application: `sl₂` and `sl₂ × sl₂` invariant dimensions on `Sym^m ⊗ Sym^n` -/

private lemma sl2DiagInv_eq_zero_off_diag {m n : ℕ} {T : Fin (m + 1) → Fin (n + 1) → ℂ}
    (hH : sl2DiagH m n T = 0) (k : Fin (m + 1)) (l : Fin (n + 1))
    (hNe : 2 * (k.1 + l.1) ≠ m + n) : T k l = 0 := by
  have hk := congrFun (congrFun hH k) l
  simp only [sl2DiagH, Pi.zero_apply] at hk
  have hCoeff : (((m : ℤ) + (n : ℤ) - 2 * (k.1 : ℤ) - 2 * (l.1 : ℤ) : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have hZ : (m : ℤ) + (n : ℤ) - 2 * (k.1 : ℤ) - 2 * (l.1 : ℤ) = 0 := Int.cast_eq_zero.mp h0
    omega
  exact (mul_eq_zero.mp hk).resolve_left hCoeff

private lemma sl2DiagInv_finrank_eq (m : ℕ) :
    Module.finrank ℂ (sl2DiagInvSubspace m m) = 1 := by
  let ev0 : sl2DiagInvSubspace m m →ₗ[ℂ] ℂ :=
    { toFun := fun T => T.1 ⟨0, Nat.zero_lt_succ m⟩ ⟨m, Nat.lt_succ_self m⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hInj : Function.Injective ev0 := by
    rw [injective_iff_map_eq_zero]
    intro T hT0
    rcases T with ⟨T, hH, hE, _⟩
    have hDiagZero : ∀ j : ℕ, (hj : j ≤ m) →
        T ⟨j, by omega⟩ ⟨m - j, by omega⟩ = 0 := by
      intro j
      induction j with
      | zero => intro _; simpa [ev0] using hT0
      | succ j ih =>
        intro hj
        have hEjl := congrFun (congrFun hE ⟨j, by omega⟩) ⟨m - (j + 1), by omega⟩
        have hkLt : j + 1 < m + 1 := by omega
        have hlLt : m - (j + 1) + 1 < m + 1 := by omega
        simp only [sl2DiagE, hkLt, hlLt, ↓reduceDIte, Pi.zero_apply] at hEjl
        have hIdx : (⟨m - (j + 1) + 1, hlLt⟩ : Fin (m + 1)) = ⟨m - j, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hIdx, ih (by omega), mul_zero, add_zero] at hEjl
        have hPos : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact (mul_eq_zero.mp hEjl).resolve_left hPos
    apply Subtype.ext
    funext k l
    by_cases hEq : k.1 + l.1 = m
    · have hlEq : l = ⟨m - k.1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hkEq : k = ⟨k.1, by omega⟩ := Fin.ext rfl
      have hTarget := hDiagZero k.1 (by omega)
      convert hTarget using 1
      exact congrArg₂ T hkEq hlEq
    · exact sl2DiagInv_eq_zero_off_diag hH k l (by omega)
  have hLe1 : Module.finrank ℂ (sl2DiagInvSubspace m m) ≤ 1 := by
    simpa [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hInj
  let T0 : Fin (m + 1) → Fin (m + 1) → ℂ := fun k l =>
    if k.1 + l.1 = m then (-1 : ℂ) ^ k.1 * (Nat.choose m k.1 : ℂ) else 0
  have hT0Mem : T0 ∈ sl2DiagInvSubspace m m := by
    refine ⟨?_, ?_, ?_⟩
    · funext k l
      simp only [sl2DiagH, T0, Pi.zero_apply]
      split_ifs with h
      · have hZ : (m : ℤ) + (m : ℤ) - 2 * (k.1 : ℤ) - 2 * (l.1 : ℤ) = 0 := by omega
        rw [hZ]; simp
      · simp
    · funext k l
      simp only [sl2DiagE, T0, Pi.zero_apply]
      by_cases hSum : k.1 + l.1 + 1 = m
      · have hkLt : k.1 + 1 < m + 1 := by omega
        have hlLt : l.1 + 1 < m + 1 := by omega
        have h1 : k.1 + 1 + l.1 = m := by omega
        have h2 : k.1 + (l.1 + 1) = m := by omega
        simp only [hkLt, hlLt, h1, h2, ↓reduceDIte, ↓reduceIte]
        have hBin : Nat.choose m (k.1 + 1) * (k.1 + 1) = Nat.choose m k.1 * (m - k.1) :=
          Nat.choose_succ_right_eq m k.1
        have hBinC : (Nat.choose m (k.1 + 1) : ℂ) * ((k.1 + 1 : ℕ) : ℂ) =
            (Nat.choose m k.1 : ℂ) * ((m - k.1 : ℕ) : ℂ) := by exact_mod_cast hBin
        have hlEq : l.1 + 1 = m - k.1 := by omega
        rw [hlEq, pow_succ]
        linear_combination (-((-1 : ℂ) ^ k.1)) * hBinC
      · have h1 : ¬ (k.1 + 1 + l.1 = m) := by omega
        have h2 : ¬ (k.1 + (l.1 + 1) = m) := by omega
        split_ifs <;> simp_all
    · funext k l
      simp only [sl2DiagF, T0, Pi.zero_apply]
      by_cases hSum : k.1 + l.1 = m + 1
      · have hkPos : 0 < k.1 := by omega
        have hlPos : 0 < l.1 := by omega
        have h1 : k.1 - 1 + l.1 = m := by omega
        have h2 : k.1 + (l.1 - 1) = m := by omega
        simp only [hkPos, hlPos, h1, h2, ↓reduceDIte, ↓reduceIte]
        have hBin : Nat.choose m ((k.1 - 1) + 1) * ((k.1 - 1) + 1) =
            Nat.choose m (k.1 - 1) * (m - (k.1 - 1)) :=
          Nat.choose_succ_right_eq m (k.1 - 1)
        have hSub1 : (k.1 - 1) + 1 = k.1 := by omega
        have hSub2 : m - (k.1 - 1) = m + 1 - k.1 := by omega
        have hSub3 : m + 1 - l.1 = k.1 := by omega
        rw [hSub1, hSub2] at hBin
        have hBinC : (Nat.choose m k.1 : ℂ) * (k.1 : ℂ) =
            (Nat.choose m (k.1 - 1) : ℂ) * ((m + 1 - k.1 : ℕ) : ℂ) := by exact_mod_cast hBin
        rw [hSub3, ← hSub1, pow_succ, hSub1]
        linear_combination (-((-1 : ℂ) ^ (k.1 - 1))) * hBinC
      · split_ifs with hkPos h1 hlPos h2 <;> simp_all <;> omega
  have hT0Ne : (⟨T0, hT0Mem⟩ : sl2DiagInvSubspace m m) ≠ 0 := by
    intro h0
    have hVal := congrFun (congrFun (congrArg Subtype.val h0) ⟨0, Nat.zero_lt_succ m⟩)
      ⟨m, Nat.lt_succ_self m⟩
    simp [T0] at hVal
  have hGe1 : 1 ≤ Module.finrank ℂ (sl2DiagInvSubspace m m) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨T0, hT0Mem⟩, hT0Ne⟩
  omega

private lemma sl2DiagInv_eq_bot_of_lt {m n : ℕ} (hmn : m < n) :
    sl2DiagInvSubspace m n = ⊥ := by
  ext T
  simp only [Submodule.mem_bot]
  constructor
  · rintro ⟨hH, hE, _⟩
    funext k l
    by_cases hSum : 2 * (k.1 + l.1) = m + n
    · set s := k.1 + l.1
      have hs : 2 * s = m + n := hSum
      have hms : m < s := by omega
      have hDown : ∀ d : ℕ, d ≤ m →
          T ⟨m - d, by omega⟩ ⟨s - (m - d), by omega⟩ = 0 := by
        intro d
        induction d with
        | zero =>
          intro _
          have hEml := congrFun (congrFun hE ⟨m, Nat.lt_succ_self m⟩) ⟨s - m - 1, by omega⟩
          have hNotK : ¬ (m + 1 < m + 1) := by omega
          have hOkL : s - m - 1 + 1 < n + 1 := by omega
          simp only [sl2DiagE, hNotK, hOkL, ↓reduceDIte, zero_add, Pi.zero_apply] at hEml
          have hIdx : (⟨s - m - 1 + 1, hOkL⟩ : Fin (n + 1)) = ⟨s - m, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hIdx] at hEml
          have hPos : ((s - m - 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simpa using (mul_eq_zero.mp hEml).resolve_left hPos
        | succ d ih =>
          intro hd
          have hEkl := congrFun (congrFun hE ⟨m - (d + 1), by omega⟩)
            ⟨s - (m - (d + 1)) - 1, by omega⟩
          have hOkK : m - (d + 1) + 1 < m + 1 := by omega
          have hOkL : s - (m - (d + 1)) - 1 + 1 < n + 1 := by omega
          simp only [sl2DiagE, hOkK, hOkL, ↓reduceDIte, Pi.zero_apply] at hEkl
          have hIdxK : (⟨m - (d + 1) + 1, hOkK⟩ : Fin (m + 1)) = ⟨m - d, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hIdxL1 : (⟨s - (m - (d + 1)) - 1, by omega⟩ : Fin (n + 1)) =
              ⟨s - (m - d), by omega⟩ := Fin.ext (by dsimp only; omega)
          have hIdxL2 : (⟨s - (m - (d + 1)) - 1 + 1, hOkL⟩ : Fin (n + 1)) =
              ⟨s - (m - (d + 1)), by omega⟩ := Fin.ext (by dsimp only; omega)
          have hTerm1 : T ⟨m - (d + 1) + 1, hOkK⟩ ⟨s - (m - (d + 1)) - 1, by omega⟩ = 0 := by
            rw [hIdxK, hIdxL1]; exact ih (by omega)
          rw [hTerm1, mul_zero, zero_add, hIdxL2] at hEkl
          have hPos : ((s - (m - (d + 1)) - 1 + 1 : ℕ) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by omega)
          exact (mul_eq_zero.mp hEkl).resolve_left hPos
      have hkEq : k = ⟨m - (m - k.1), by omega⟩ := Fin.ext (by dsimp only; omega)
      have hlEq : l = ⟨s - (m - (m - k.1)), by omega⟩ := Fin.ext (by dsimp only; omega)
      have hTarget := hDown (m - k.1) (by omega)
      convert hTarget using 1
      exact congrArg₂ T hkEq hlEq
    · exact sl2DiagInv_eq_zero_off_diag hH k l hSum
  · intro h; rw [h]; exact Submodule.zero_mem _

private lemma sl2DiagInv_eq_bot_of_gt {m n : ℕ} (hnm : n < m) :
    sl2DiagInvSubspace m n = ⊥ := by
  ext T
  simp only [Submodule.mem_bot]
  constructor
  · rintro ⟨hH, hE, _⟩
    funext k l
    by_cases hSum : 2 * (k.1 + l.1) = m + n
    · set s := k.1 + l.1
      have hs : 2 * s = m + n := hSum
      have hns : n < s := by omega
      have hDown : ∀ d : ℕ, d ≤ n →
          T ⟨s - (n - d), by omega⟩ ⟨n - d, by omega⟩ = 0 := by
        intro d
        induction d with
        | zero =>
          intro _
          have hEkl := congrFun (congrFun hE ⟨s - n - 1, by omega⟩) ⟨n, Nat.lt_succ_self n⟩
          have hOkK : s - n - 1 + 1 < m + 1 := by omega
          have hNotL : ¬ (n + 1 < n + 1) := by omega
          simp only [sl2DiagE, hOkK, hNotL, ↓reduceDIte, add_zero, Pi.zero_apply] at hEkl
          have hIdx : (⟨s - n - 1 + 1, hOkK⟩ : Fin (m + 1)) = ⟨s - n, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hIdx] at hEkl
          have hPos : ((s - n - 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simpa using (mul_eq_zero.mp hEkl).resolve_left hPos
        | succ d ih =>
          intro hd
          have hEkl := congrFun (congrFun hE ⟨s - (n - (d + 1)) - 1, by omega⟩)
            ⟨n - (d + 1), by omega⟩
          have hOkK : s - (n - (d + 1)) - 1 + 1 < m + 1 := by omega
          have hOkL : n - (d + 1) + 1 < n + 1 := by omega
          simp only [sl2DiagE, hOkK, hOkL, ↓reduceDIte, Pi.zero_apply] at hEkl
          have hIdxL : (⟨n - (d + 1) + 1, hOkL⟩ : Fin (n + 1)) = ⟨n - d, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hIdxK1 : (⟨s - (n - (d + 1)) - 1, by omega⟩ : Fin (m + 1)) =
              ⟨s - (n - d), by omega⟩ := Fin.ext (by dsimp only; omega)
          have hIdxK2 : (⟨s - (n - (d + 1)) - 1 + 1, hOkK⟩ : Fin (m + 1)) =
              ⟨s - (n - (d + 1)), by omega⟩ := Fin.ext (by dsimp only; omega)
          have hTerm2 : T ⟨s - (n - (d + 1)) - 1, by omega⟩ ⟨n - (d + 1) + 1, hOkL⟩ = 0 := by
            rw [hIdxK1, hIdxL]; exact ih (by omega)
          rw [hTerm2, mul_zero, add_zero, hIdxK2] at hEkl
          have hPos : ((s - (n - (d + 1)) - 1 + 1 : ℕ) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by omega)
          exact (mul_eq_zero.mp hEkl).resolve_left hPos
      have hkEq : k = ⟨s - (n - (n - l.1)), by omega⟩ := Fin.ext (by dsimp only; omega)
      have hlEq : l = ⟨n - (n - l.1), by omega⟩ := Fin.ext (by dsimp only; omega)
      have hTarget := hDown (n - l.1) (by omega)
      convert hTarget using 1
      exact congrArg₂ T hkEq hlEq
    · exact sl2DiagInv_eq_zero_off_diag hH k l hSum
  · intro h; rw [h]; exact Submodule.zero_mem _

private lemma sl2DiagInv_finrank (m n : ℕ) :
    Module.finrank ℂ (sl2DiagInvSubspace m n) = if m = n then 1 else 0 := by
  by_cases hEq : m = n
  · subst hEq; simpa using sl2DiagInv_finrank_eq m
  · simp only [hEq, ↓reduceIte]
    rcases lt_or_gt_of_ne hEq with hLt | hGt
    · rw [sl2DiagInv_eq_bot_of_lt hLt, finrank_bot]
    · rw [sl2DiagInv_eq_bot_of_gt hGt, finrank_bot]

private lemma sl2ProdInv_finrank (m n : ℕ) :
    Module.finrank ℂ (sl2ProdInvSubspace m n) = if m = 0 ∧ n = 0 then 1 else 0 := by
  by_cases h0 : m = 0 ∧ n = 0
  · rcases h0 with ⟨rfl, rfl⟩
    have hTop : sl2ProdInvSubspace 0 0 = ⊤ := by
      ext T
      simp only [Submodule.mem_top, iff_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> funext k l <;>
        fin_cases k <;> fin_cases l <;>
        simp [sl2LeftH, sl2LeftE, sl2RightH, sl2RightE]
    rw [hTop, finrank_top, Module.finrank_pi_fintype]
    simp
  · simp only [h0, ↓reduceIte]
    have hBot : sl2ProdInvSubspace m n = ⊥ := by
      ext T
      simp only [Submodule.mem_bot]
      constructor
      · rintro ⟨hLH, hLE, hRH, hRE⟩
        funext k l
        by_cases hm : m ≠ 0
        · by_cases hk : k.1 = 0
          · have h1 := congrFun (congrFun hLH k) l
            simp only [sl2LeftH, hk, Nat.cast_zero, mul_zero, sub_zero, Int.cast_natCast,
              Pi.zero_apply] at h1
            exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hm)
          · have h1 := congrFun (congrFun hLE ⟨k.1 - 1, by omega⟩) l
            have hOk : k.1 - 1 + 1 < m + 1 := by omega
            simp only [sl2LeftE, hOk, ↓reduceDIte, Pi.zero_apply] at h1
            have hIdx : (⟨k.1 - 1 + 1, hOk⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp only; omega)
            rw [hIdx] at h1
            exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (by omega))
        · have hn : n ≠ 0 := fun hn0 => h0 ⟨not_not.mp hm, hn0⟩
          by_cases hl : l.1 = 0
          · have h1 := congrFun (congrFun hRH k) l
            simp only [sl2RightH, hl, Nat.cast_zero, mul_zero, sub_zero, Int.cast_natCast,
              Pi.zero_apply] at h1
            exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hn)
          · have h1 := congrFun (congrFun hRE k) ⟨l.1 - 1, by omega⟩
            have hOk : l.1 - 1 + 1 < n + 1 := by omega
            simp only [sl2RightE, hOk, ↓reduceDIte, Pi.zero_apply] at h1
            have hIdx : (⟨l.1 - 1 + 1, hOk⟩ : Fin (n + 1)) = l := Fin.ext (by dsimp only; omega)
            rw [hIdx] at h1
            exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (by omega))
      · intro h; rw [h]; exact Submodule.zero_mem _
    rw [hBot, finrank_bot]

theorem remark_4_2_sl2_pairing_dim_application_proof (m n : ℕ) (P : PairRepresentationData) :
    Module.finrank ℂ (sl2DiagInvSubspace m n) = (if m = n then 1 else 0) ∧
    Module.finrank ℂ (sl2ProdInvSubspace m n) = (if m = 0 ∧ n = 0 then 1 else 0) ∧
    (if P.isQuadTwist then
      Module.finrank ℂ (sl2DiagInvSubspace P.scope.m P.scope.n)
     else
      Module.finrank ℂ (sl2ProdInvSubspace P.scope.m P.scope.n)) =
      P.connectedPairingDim := by
  refine ⟨sl2DiagInv_finrank m n, sl2ProdInv_finrank m n, ?_⟩
  rw [sl2DiagInv_finrank, sl2ProdInv_finrank]
  unfold PairRepresentationData.connectedPairingDim
  by_cases hQ : P.isQuadTwist <;> by_cases hEq : P.scope.m = P.scope.n <;>
    by_cases h0 : P.scope.m = 0 <;> by_cases hn : P.scope.n = 0 <;>
    simp_all

/-! ### Lemma 4.3 & Theorem 4.1 application: Termwise Fejér--Laplace + Full GRH Specialization -/

private lemma termwise_fejer_laplace (L z α : ℝ) (c : ℂ) (hL : 0 < L) (hz : 0 < z) :
    z ^ 2 * ∫ X in Set.Ioi (0 : ℝ),
      Real.exp (-z * X) *
        (if L < X then
          (((X - L) * L : ℝ) : ℂ) * c *
            Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (L : ℂ))
        else 0).re =
    ((L : ℂ) * c *
      Complex.exp (-((1 : ℂ) / 2 + (z : ℂ) + (α : ℂ) * Complex.I) * (L : ℂ))).re := by
  set C0 : ℝ := ((L : ℂ) * c *
    Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (L : ℂ))).re
  have hFactor : ∀ X : ℝ,
      (if L < X then
        (((X - L) * L : ℝ) : ℂ) * c *
          Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (L : ℂ))
      else 0).re =
      (Set.Ioi L).indicator (fun X => (X - L) * C0) X := by
    intro X
    by_cases hLX : L < X
    · have hMem : X ∈ Set.Ioi L := hLX
      simp only [hLX, ↓reduceIte]
      rw [Set.indicator_of_mem hMem]
      have hMul : (((X - L) * L : ℝ) : ℂ) * c *
            Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (L : ℂ)) =
          ((X - L : ℝ) : ℂ) * ((L : ℂ) * c *
            Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (L : ℂ))) := by
        push_cast; ring
      rw [hMul, Complex.re_ofReal_mul]
    · have hNotMem : X ∉ Set.Ioi L := hLX
      simp only [hLX, ↓reduceIte]
      rw [Set.indicator_of_notMem hNotMem, Complex.zero_re]
  have hIntegrand : (fun X : ℝ => Real.exp (-z * X) *
      (if L < X then
        (((X - L) * L : ℝ) : ℂ) * c *
          Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (L : ℂ))
      else 0).re) =
      (Set.Ioi L).indicator (fun X => Real.exp (-z * X) * ((X - L) * C0)) := by
    funext X
    rw [hFactor X]
    by_cases hMem : X ∈ Set.Ioi L
    · simp [Set.indicator_of_mem hMem]
    · simp [Set.indicator_of_notMem hMem]
  rw [hIntegrand, MeasureTheory.setIntegral_indicator measurableSet_Ioi]
  have hInter : Set.Ioi (0 : ℝ) ∩ Set.Ioi L = Set.Ioi L :=
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hL.le)
  rw [hInter]
  have hShift :
      ∫ X in Set.Ioi L, Real.exp (-z * X) * ((X - L) * C0) =
        ∫ Y in Set.Ioi (0 : ℝ), Real.exp (-z * (Y + L)) * ((Y + L - L) * C0) := by
    have hEq := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun X : ℝ => (Set.Ioi L).indicator (fun X => Real.exp (-z * X) * ((X - L) * C0)) X) L
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← hEq,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
    congr 1
    funext Y
    by_cases hY : 0 < Y
    · have hYL : L < Y + L := by linarith
      simp [Set.indicator_of_mem (show Y ∈ Set.Ioi 0 from hY),
        Set.indicator_of_mem (show Y + L ∈ Set.Ioi L from hYL)]
    · have hYL : ¬ (L < Y + L) := by linarith
      simp [Set.indicator_of_notMem (show Y ∉ Set.Ioi 0 from hY),
        Set.indicator_of_notMem (show Y + L ∉ Set.Ioi L from hYL)]
  rw [hShift]
  have hPull :
      (fun Y : ℝ => Real.exp (-z * (Y + L)) * ((Y + L - L) * C0)) =
      (fun Y : ℝ => (Real.exp (-z * L) * C0) * (Real.exp (-z * Y) * Y)) := by
    funext Y
    have hExp : Real.exp (-z * (Y + L)) = Real.exp (-z * L) * Real.exp (-z * Y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hExp, add_sub_cancel_right]
    ring
  rw [hPull, MeasureTheory.integral_const_mul]
  have hMom := theorem_4_1_laplace_linear_moment_proof z hz
  have hLHS : z ^ 2 * ((Real.exp (-z * L) * C0) *
      ∫ Y in Set.Ioi (0 : ℝ), Real.exp (-z * Y) * Y) = Real.exp (-z * L) * C0 := by
    calc
      z ^ 2 * ((Real.exp (-z * L) * C0) * ∫ Y in Set.Ioi (0 : ℝ), Real.exp (-z * Y) * Y)
          = (Real.exp (-z * L) * C0) * (z ^ 2 * ∫ Y in Set.Ioi (0 : ℝ), Real.exp (-z * Y) * Y) := by
            ring
      _ = (Real.exp (-z * L) * C0) * 1 := by rw [hMom]
      _ = Real.exp (-z * L) * C0 := mul_one _
  rw [hLHS]
  have hExpC :
      Complex.exp (-((1 : ℂ) / 2 + (z : ℂ) + (α : ℂ) * Complex.I) * (L : ℂ)) =
        ((Real.exp (-z * L) : ℝ) : ℂ) *
          Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (L : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hExpC]
  have hAssoc : (L : ℂ) * c * (((Real.exp (-z * L) : ℝ) : ℂ) *
      Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (L : ℂ))) =
      ((Real.exp (-z * L) : ℝ) : ℂ) * ((L : ℂ) * c *
        Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (L : ℂ))) := by ring
  rw [hAssoc, Complex.re_ofReal_mul]

private lemma hasDerivAt_schwarz_conj {f : ℂ → ℂ} {w f' : ℂ}
    (hf : HasDerivAt f f' (starRingEnd ℂ w)) :
    HasDerivAt (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ f') w := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hConjCont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
  have hConj0 : Tendsto (starRingEnd ℂ) (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hAt0 : ContinuousAt (starRingEnd ℂ) (0 : ℂ) := hConjCont.continuousAt
      simpa using hAt0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [mem_compl_iff, mem_singleton_iff] at ht ⊢
      intro h0
      exact ht (by simpa using congrArg (starRingEnd ℂ) h0)
  have hLim : Tendsto (fun t : ℂ => starRingEnd ℂ
      ((starRingEnd ℂ t)⁻¹ • (f (starRingEnd ℂ w + starRingEnd ℂ t) - f (starRingEnd ℂ w))))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (starRingEnd ℂ f')) :=
    (hConjCont.continuousAt.tendsto).comp (hf.comp hConj0)
  refine hLim.congr fun t => ?_
  simp only [smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma schwarz_laplace_continue (B : BrauerComplementTransferContext) (α : ℝ) :
    ∀ z : ℝ, 0 < z →
      (-(deriv B.comp.normalizedUnit ((1 : ℂ) / 2 + (z : ℂ) + (α : ℂ) * Complex.I) /
        B.comp.normalizedUnit ((1 : ℂ) / 2 + (z : ℂ) + (α : ℂ) * Complex.I))).re =
      z ^ 2 * ∫ X in Set.Ioi (0 : ℝ),
        Real.exp (-z * X) * (B.comp.complementField.placeFejerRamp ∅ α X).re := by
  have hB_unit : HolomorphicUnitOn B.comp.normalizedUnit (HalfPlaneGt ((1 : ℝ) / 2)) :=
    (theorem_3_4_pure_tensor_comparison_proof B.comp).2.2.2.1
  have hOpen0 : IsOpen (HalfPlaneGt (0 : ℝ)) := isOpen_lt continuous_const Complex.continuous_re
  have hOpenHalf : IsOpen (HalfPlaneGt ((1 : ℝ) / 2)) :=
    isOpen_lt continuous_const Complex.continuous_re
  let shift : ℂ → ℂ := fun w => (1 : ℂ) / 2 + w + (α : ℂ) * Complex.I
  let g : ℂ → ℂ := fun w => -(deriv B.comp.normalizedUnit (shift w) / B.comp.normalizedUnit (shift w))
  have hShiftMem : ∀ w ∈ HalfPlaneGt 0, shift w ∈ HalfPlaneGt ((1 : ℝ) / 2) := by
    intro w hw
    show (1 : ℝ) / 2 < (shift w).re
    have hRe : (shift w).re = (1 : ℝ) / 2 + w.re := by simp [shift]
    linarith [show (0 : ℝ) < w.re from hw]
  have hgDiff : DifferentiableOn ℂ g (HalfPlaneGt 0) := by
    intro w hw
    have hShiftDiff : DifferentiableAt ℂ shift w :=
      ((differentiableAt_const _).add differentiableAt_id).add (differentiableAt_const _)
    have hBAna : AnalyticAt ℂ B.comp.normalizedUnit (shift w) :=
      hB_unit.1.analyticAt (hOpenHalf.mem_nhds (hShiftMem w hw))
    have hDerivDiff : DifferentiableAt ℂ (deriv B.comp.normalizedUnit) (shift w) :=
      hBAna.deriv.differentiableAt
    have hNum : DifferentiableAt ℂ (fun z => deriv B.comp.normalizedUnit (shift z)) w :=
      hDerivDiff.comp w hShiftDiff
    have hDen : DifferentiableAt ℂ (fun z => B.comp.normalizedUnit (shift z)) w :=
      hBAna.differentiableAt.comp w hShiftDiff
    exact ((hNum.div hDen (hB_unit.2 (shift w) (hShiftMem w hw))).neg).differentiableWithinAt
  let gSym : ℂ → ℂ := fun w => (g w + starRingEnd ℂ (g (starRingEnd ℂ w))) / 2
  have hgSymDiff : DifferentiableOn ℂ gSym (HalfPlaneGt 0) := by
    intro w hw
    have hwConj : starRingEnd ℂ w ∈ HalfPlaneGt 0 := by
      show (0 : ℝ) < (starRingEnd ℂ w).re
      rw [Complex.conj_re]
      exact hw
    have hg1 : DifferentiableAt ℂ g w := hgDiff.differentiableAt (hOpen0.mem_nhds hw)
    have hg2 : DifferentiableAt ℂ g (starRingEnd ℂ w) :=
      hgDiff.differentiableAt (hOpen0.mem_nhds hwConj)
    have hConjDiff : DifferentiableAt ℂ (fun z => starRingEnd ℂ (g (starRingEnd ℂ z))) w :=
      (hasDerivAt_schwarz_conj hg2.hasDerivAt).differentiableAt
    exact ((hg1.add hConjDiff).div_const 2).differentiableWithinAt
  have hAnaLap : AnalyticOnNhd ℂ (B.laplaceHol α) (HalfPlaneGt 0) :=
    (B.hLaplaceHolDiff α).analyticOnNhd hOpen0
  have hAnaSym : AnalyticOnNhd ℂ gSym (HalfPlaneGt 0) := hgSymDiff.analyticOnNhd hOpen0
  have h2Mem : (2 : ℂ) ∈ HalfPlaneGt 0 := by show (0 : ℝ) < (2 : ℂ).re; norm_num
  have hFreq : ∃ᶠ w in nhdsWithin (2 : ℂ) {(2 : ℂ)}ᶜ, B.laplaceHol α w = gSym w := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    rcases hU with ⟨V, hVOpen, h2V, hSub⟩
    rcases Metric.isOpen_iff.mp hVOpen (2 : ℂ) h2V with ⟨ε, hεPos, hBall⟩
    let δ : ℝ := min (ε / 2) 1
    have hδPos : 0 < δ := lt_min (by linarith) (by norm_num)
    let w : ℂ := ((2 + δ : ℝ) : ℂ)
    have hwNe2 : w ≠ 2 := by
      intro hEq
      have hRe := congrArg Complex.re hEq
      simp only [w, Complex.ofReal_re, Complex.re_ofNat] at hRe
      linarith
    have hwBall : w ∈ Metric.ball (2 : ℂ) ε := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have hSubC : w - 2 = (δ : ℂ) := by dsimp [w]; push_cast; ring
      rw [hSubC, Complex.norm_real, Real.norm_of_nonneg hδPos.le]
      have h1 : δ ≤ ε / 2 := min_le_left _ _
      linarith
    have hwU : w ∈ U := hSub ⟨hBall hwBall, hwNe2⟩
    refine ⟨w, hwU, ?_⟩
    have hPos : 0 < 2 + δ := by linarith
    have hGtHalf : (1 : ℝ) / 2 < 2 + δ := by linarith
    rw [B.hLaplaceHolReal α (2 + δ) hPos, ← B.hFejerLaplaceRight α (2 + δ) hGtHalf]
    dsimp [gSym, g, shift, w]
    rw [Complex.conj_ofReal, Complex.add_conj]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.neg_re, Complex.ofReal_neg]
    ring
  have hEqOn := hAnaLap.eqOn_of_preconnected_of_frequently_eq hAnaSym
    (isPreconnected_halfPlaneGt 0) h2Mem hFreq
  intro z hz
  have hzMem : (z : ℂ) ∈ HalfPlaneGt 0 := by show (0 : ℝ) < ((z : ℂ)).re; simpa using hz
  have hAtZ := hEqOn hzMem
  rw [B.hLaplaceHolReal α z hz] at hAtZ
  have hSymZ : gSym (z : ℂ) = ((g (z : ℂ)).re : ℂ) := by
    dsimp [gSym]
    rw [Complex.conj_ofReal, Complex.add_conj]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hSymZ] at hAtZ
  exact (Complex.ofReal_injective hAtZ).symm

theorem theorem_4_1_brauer_complement_transfer_application_proof
    (B : BrauerComplementTransferContext) :
    let S := B.cmField.toSimultaneousAutomorphyContext
    (∀ (L z α : ℝ) (c : ℂ), 0 < L → 0 < z →
      z ^ 2 * ∫ X in Set.Ioi (0 : ℝ),
        Real.exp (-z * X) *
          (if L < X then
            (((X - L) * L : ℝ) : ℂ) * c *
              Complex.exp (-((1 : ℂ) / 2 + (α : ℂ) * Complex.I) * (L : ℂ))
          else 0).re =
      ((L : ℂ) * c *
        Complex.exp (-((1 : ℂ) / 2 + (z : ℂ) + (α : ℂ) * Complex.I) * (L : ℂ))).re) ∧
    (S.subField S.fieldP S.fieldH' ∧ B.cmField.subField B.cmField.fieldB_nor S.fieldH' ∧
      S.sigOf S.fieldH' = .cm ∧ S.isGaloisOverQ S.fieldH' ∧
      S.unramifiedIn S.p₁ S.fieldH' ∧ S.unramifiedIn S.p₂ S.fieldH' ∧
      S.splitsInBNor S.p₁ ∧ S.splitsInBNor S.p₂ ∧
      ∀ K, S.subField S.fieldF K → S.subField K S.fieldH' → S.isSolvableBelow K →
        S.hasCuspidalRealization K) ∧
    (Module.finrank ℂ B.rep.V_tau : ℂ) =
      ∑ b : Fin B.brauer.numFactors,
        (B.brauer.d b : ℂ) *
          ((Fintype.card B.brauer.GalH' : ℂ) / (Fintype.card (B.brauer.subJ b) : ℂ)) ∧
    MeromorphicOn B.brauer.Λ Set.univ ∧
    HolomorphicUnitOn B.brauer.ε Set.univ ∧
    (∀ u : ℂ, B.brauer.Λ u = B.brauer.ε u * B.brauer.Λ_dual (1 - u)) ∧
    Differentiable ℂ B.continuedQuotient ∧
    (∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 → B.continuedQuotient u ≠ 0) ∧
    (∀ u : ℂ, B.brauer.Λ =ᶠ[nhdsWithin u {u}ᶜ]
      fun z => B.continuedQuotient z * (B.Λ_F z) ^ B.rep.invariantDim) ∧
    meromorphicOrderAt B.brauer.Λ 0 = -(B.rep.invariantDim : ℤ) ∧
    meromorphicOrderAt B.brauer.Λ 1 = -(B.rep.invariantDim : ℤ) ∧
    (∀ u : ℂ, u ≠ 0 → u ≠ 1 → (0 : WithTop ℤ) ≤ meromorphicOrderAt B.brauer.Λ u) ∧
    (∀ u : ℂ, (0 : WithTop ℤ) < meromorphicOrderAt B.brauer.Λ u → u.re = (1 : ℝ) / 2) ∧
    (∀ s : ℂ,
      (0 : WithTop ℤ) < meromorphicOrderAt
        (fun z => B.brauer.Λ (z - (B.rep.scope.weight : ℂ) / 2)) s →
      s.re = ((B.rep.scope.weight : ℝ) + 1) / 2) := by
  let C : CompletedLFunctionContext :=
    { rep := B.rep
      automorphy := B.cmField.toSimultaneousAutomorphyContext
      hAutomorphyScope := B.hRepScope
      brauer := B.brauer
      comp := B.comp
      comp_dual := B.comp_dual
      hCompBaseField := B.hCompBaseField
      hCompObsEqBaseField := B.hCompObsEqBaseField
      hCompDualBaseField := B.hCompDualBaseField
      hCompDualObsEqBaseField := B.hCompDualObsEqBaseField
      hCompBase := B.hCompBase
      hCompObsEqBase := B.hCompObsEqBase
      hCompDualBase := B.hCompDualBase
      hCompDualObsEqBase := B.hCompDualObsEqBase
      hCompWeight := B.hCompWeight
      hCompDualWeight := B.hCompDualWeight
      hCompFactor₁ := B.hCompFactor₁
      hCompFactor₂ := B.hCompFactor₂
      hCompDualFactor₁ := B.hCompDualFactor₁
      hCompDualFactor₂ := B.hCompDualFactor₂
      hCompInv := B.hCompInv
      hCompDualInv := B.hCompDualInv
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
      q := fun u => B.q_loc u * (B.R_S u * (B.Γ_F u)⁻¹) ^ B.rep.invariantDim
      q_dual := fun u => B.q_loc_dual u * (B.R_S u * (B.Γ_F u)⁻¹) ^ B.rep.invariantDim
      hq_unit :=
        ⟨B.hq_loc_unit.1.mul (DifferentiableOn.pow
          (B.hRS_unit.1.mul (B.hΓ_F_unit.1.inv B.hΓ_F_unit.2)) _),
          fun u hu => mul_ne_zero (B.hq_loc_unit.2 u hu)
            (pow_ne_zero _ (mul_ne_zero (B.hRS_unit.2 u hu) (inv_ne_zero (B.hΓ_F_unit.2 u hu))))⟩
      hq_dual_unit :=
        ⟨B.hq_loc_dual_unit.1.mul (DifferentiableOn.pow
          (B.hRS_unit.1.mul (B.hΓ_F_unit.1.inv B.hΓ_F_unit.2)) _),
          fun u hu => mul_ne_zero (B.hq_loc_dual_unit.2 u hu)
            (pow_ne_zero _ (mul_ne_zero (B.hRS_unit.2 u hu) (inv_ne_zero (B.hΓ_F_unit.2 u hu))))⟩
      hEulerLocalRatio := fun u hu => by
        have hu0 : u ∈ HalfPlaneGt 0 := by show (0 : ℝ) < u.re; linarith [show (1 : ℝ) < u.re from hu]
        have hExpEq : expectedInvDim B.comp.parity.w B.comp.parity.evenInvDim = B.rep.invariantDim :=
          B.comp.hInvDimMatch.symm.trans B.hCompInv
        have hLoc := B.hLocalEulerMatch u hu
        have hEul := B.comp.hEulerAbsoluteConv u hu
        have hW : (B.comp.parity.w : ℂ) = (B.rep.scope.weight : ℂ) := by exact_mod_cast B.hCompWeight
        rw [hW, B.hCompZetaEq u hu, hExpEq] at hEul
        have hEul' : B.comp.L_incomplete (u + (B.rep.scope.weight : ℂ) / 2) =
            B.comp.normalizedUnit u * (B.R_S u * B.ζ_F u) ^ B.rep.invariantDim := hEul
        rw [hLoc, hEul', B.hΛ_F_eq_Γζ u hu0]
        have hΓne : (B.Γ_F u) ^ B.rep.invariantDim ≠ 0 := pow_ne_zero _ (B.hΓ_F_unit.2 u hu0)
        have hζne : (B.ζ_F u) ^ B.rep.invariantDim ≠ 0 := pow_ne_zero _ (B.hZetaRightNe u hu)
        rw [mul_pow, mul_pow, mul_pow, inv_pow]
        field_simp [hΓne, hζne]
      hEulerLocalRatioDual := fun u hu => by
        have hu0 : u ∈ HalfPlaneGt 0 := by show (0 : ℝ) < u.re; linarith [show (1 : ℝ) < u.re from hu]
        have hExpEq :
            expectedInvDim B.comp_dual.parity.w B.comp_dual.parity.evenInvDim = B.rep.invariantDim :=
          B.comp_dual.hInvDimMatch.symm.trans B.hCompDualInv
        have hLoc := B.hLocalEulerMatchDual u hu
        have hEul := B.comp_dual.hEulerAbsoluteConv u hu
        have hW : (B.comp_dual.parity.w : ℂ) = (B.rep.scope.weight : ℂ) := by
          exact_mod_cast B.hCompDualWeight
        rw [hW, B.hCompDualZetaEq u hu, hExpEq] at hEul
        have hEul' : B.comp_dual.L_incomplete (u + (B.rep.scope.weight : ℂ) / 2) =
            B.comp_dual.normalizedUnit u * (B.R_S u * B.ζ_F u) ^ B.rep.invariantDim := hEul
        rw [hLoc, hEul', B.hΛ_F_eq_Γζ u hu0]
        have hΓne : (B.Γ_F u) ^ B.rep.invariantDim ≠ 0 := pow_ne_zero _ (B.hΓ_F_unit.2 u hu0)
        have hζne : (B.ζ_F u) ^ B.rep.invariantDim ≠ 0 := pow_ne_zero _ (B.hZetaRightNe u hu)
        rw [mul_pow, mul_pow, mul_pow, inv_pow]
        field_simp [hΓne, hζne]
      hFejerInt := B.hFejerInt
      hFejerSmallX := B.hFejerSmallX
      hFejerLaplace := schwarz_laplace_continue B }
  have hL43 := lemma_4_3_simultaneous_automorphy_proof B.cmField.toSimultaneousAutomorphyContext
  have h41 := theorem_4_1_completed_grh_proof C
  exact ⟨fun L z α c hL hz => termwise_fejer_laplace L z α c hL hz,
    ⟨hL43.1, B.cmField.hCompRight _ _, hL43.2⟩, h41⟩

end RMSatoTate.Proofs
