-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import RMSatoTate.Defs.Analytic
public import RMSatoTate.Defs.Applications
public import RMSatoTate.Defs.Core
public import RMSatoTate.Proofs.Section3Comparison

/-!
# Section 3 Application Proofs

Proves:
- `lemma_3_2_monodromy_su2_and_torus_application_proof`
- `theorem_3_6_labeled_copy_and_basechange_core`
- `theorem_3_4_global_clifford_representation_application_proof`
-/

public section

open scoped BigOperators Matrix
open Filter Set
open RMSatoTate.Defs

namespace RMSatoTate.Proofs

/-! ### Lemma 3.2 application: Acyclic Cor. 2.3 `Sym^4` pole order + paper-direction CM torus comparison -/

private lemma sym4X2Y2_ne_zero : sym4X2Y2 ≠ 0 := by
  intro h
  have h2 := congrFun h ⟨2, by decide⟩
  simp [sym4X2Y2] at h2

private lemma sym4X2Y2_fixed_diag (ζ : ℂ) : sym4DiagAct ζ sym4X2Y2 = sym4X2Y2 := by
  funext k; fin_cases k <;> simp [sym4DiagAct, sym4X2Y2]

private lemma sym4X2Y2_fixed_antiDiag (ζ : ℂ) : sym4AntiDiagAct ζ sym4X2Y2 = sym4X2Y2 := by
  funext k; fin_cases k <;> simp [sym4AntiDiagAct, sym4X2Y2]

theorem lemma_3_2_monodromy_su2_and_torus_application_proof (M : MonodromyImageAndTorusContext) :
    (∀ i : Fin M.r, M.cls i = .fullSU2) ∧
    (∀ n : Fin M.c → ℤ, M.annMeasured n ↔ M.resT n = 0) := by
  constructor
  · intro i
    have hUnit : HolomorphicUnitOn (fun u => Complex.exp ((M.sym4Field i).induced.logEulerLimit u))
        (HalfPlaneGt ((1 : ℝ) / 2)) :=
      ⟨(primeEstimate_logEulerLimit_diff (M.sym4Field i).induced).cexp,
        fun _ _ => Complex.exp_ne_zero _⟩
    have h1Mem : (1 : ℂ) ∈ HalfPlaneGt ((1 : ℝ) / 2) := by
      show (1 : ℝ) / 2 < (1 : ℂ).re; norm_num
    have hOpenHalf : IsOpen (HalfPlaneGt ((1 : ℝ) / 2)) :=
      isOpen_lt continuous_const Complex.continuous_re
    have hOpen1 : IsOpen (HalfPlaneGt (1 : ℝ)) :=
      isOpen_lt continuous_const Complex.continuous_re
    have hNormAna : AnalyticAt ℂ (fun u => Complex.exp ((M.sym4Field i).induced.logEulerLimit u)) 1 :=
      hUnit.1.analyticAt (hOpenHalf.mem_nhds h1Mem)
    have hNormNe : Complex.exp ((M.sym4Field i).induced.logEulerLimit 1) ≠ 0 := hUnit.2 1 h1Mem
    have hNormOrd0 :
        meromorphicOrderAt (fun u => Complex.exp ((M.sym4Field i).induced.logEulerLimit u)) 1 =
          (0 : ℤ) := by
      rw [meromorphicOrderAt_eq_int_iff hNormAna.meromorphicAt]
      exact ⟨_, hNormAna, hNormNe, Filter.Eventually.of_forall fun _ => by simp⟩
    set d_i := Module.finrank ℂ (linearFixedSubspace (M.sym4Act i))
    let rhs : ℂ → ℂ := fun u =>
      Complex.exp ((M.sym4Field i).induced.logEulerLimit u) * (M.zeta_sym4 i u) ^ d_i
    have hRhsMero : MeromorphicOn rhs (HalfPlaneGt ((1 : ℝ) / 2)) := by
      have hExpMero : MeromorphicOn (fun u => Complex.exp ((M.sym4Field i).induced.logEulerLimit u))
          (HalfPlaneGt ((1 : ℝ) / 2)) := fun z hz =>
        (hUnit.1.analyticAt (hOpenHalf.mem_nhds hz)).meromorphicAt
      exact hExpMero.mul ((M.hSym4ZetaMero i).pow d_i)
    have hDMero : MeromorphicOn (fun u => M.L_sym4 i u - rhs u) (HalfPlaneGt ((1 : ℝ) / 2)) :=
      (M.hSym4Mero i).sub hRhsMero
    have hDAt2 : meromorphicOrderAt (fun u => M.L_sym4 i u - rhs u) (2 : ℂ) = ⊤ := by
      rw [meromorphicOrderAt_eq_top_iff]
      have hMem2 : (2 : ℂ) ∈ HalfPlaneGt 1 := by show (1 : ℝ) < (2 : ℂ).re; norm_num
      refine Filter.eventually_of_mem (nhdsWithin_le_nhds (hOpen1.mem_nhds hMem2)) fun z hz => ?_
      dsimp [rhs]; rw [M.hSym4Euler i z hz, sub_self]
    have h2Mem : (2 : ℂ) ∈ HalfPlaneGt ((1 : ℝ) / 2) := by
      show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num
    have hTop1 : meromorphicOrderAt (fun u => M.L_sym4 i u - rhs u) 1 = ⊤ :=
      hDMero.meromorphicOrderAt_eq_top_of_isPreconnected (isPreconnected_halfPlaneGt _) h2Mem h1Mem hDAt2
    have hGerm1 : M.L_sym4 i =ᶠ[nhdsWithin 1 {1}ᶜ] rhs := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp hTop1] with z hz
      exact sub_eq_zero.mp hz
    have hZetaMero1 : MeromorphicAt (M.zeta_sym4 i) 1 := M.hSym4ZetaMero i 1 h1Mem
    have hOrdCont : meromorphicOrderAt (M.L_sym4 i) 1 = -(d_i : ℤ) := by
      rw [meromorphicOrderAt_congr hGerm1]
      change meromorphicOrderAt
        ((fun u => Complex.exp ((M.sym4Field i).induced.logEulerLimit u)) *
          ((M.zeta_sym4 i) ^ d_i)) 1 = -(d_i : ℤ)
      rw [meromorphicOrderAt_mul hNormAna.meromorphicAt (hZetaMero1.pow d_i),
          hNormOrd0, WithTop.coe_zero, zero_add, meromorphicOrderAt_pow hZetaMero1, M.hSym4ZetaPole i]
      change ((d_i : ℤ) : WithTop ℤ) * ((-1 : ℤ) : WithTop ℤ) = (-(d_i : ℤ) : WithTop ℤ)
      rw [← WithTop.coe_mul]
      congr 1; ring
    have hNonneg := M.hSym4HoloAt1 i
    rw [hOrdCont] at hNonneg
    have hZ : (0 : ℤ) ≤ -(d_i : ℤ) := WithTop.coe_le_coe.mp hNonneg
    have hFixedZero : Module.finrank ℂ (linearFixedSubspace (M.sym4Act i)) = 0 := by omega
    have hNoInv : ∀ v : Fin 5 → ℂ, (∀ g : M.K_i i, M.sym4Act i g v = v) → v = 0 := by
      intro v hv
      have hMem : v ∈ linearFixedSubspace (M.sym4Act i) := hv
      have hBot : linearFixedSubspace (M.sym4Act i) = ⊥ :=
        Submodule.finrank_eq_zero.mp hFixedZero
      rw [hBot, Submodule.mem_bot] at hMem
      exact hMem
    cases hCls : M.cls i with
    | finiteGroup => exact absurd hCls (M.hInfinite i)
    | insideNormalizerOfTorus =>
      have hZero : sym4X2Y2 = 0 := by
        apply hNoInv sym4X2Y2
        intro g
        rcases M.hNormalizerModel i hCls g with ⟨ζ, hD | hA⟩
        · rw [hD]; exact sym4X2Y2_fixed_diag ζ
        · rw [hA]; exact sym4X2Y2_fixed_antiDiag ζ
      exact absurd hZero sym4X2Y2_ne_zero
    | fullSU2 => rfl
  · intro n
    constructor
    · intro hAnn
      have h2 : (2 : ℕ) • M.resT n = 0 := by
        rw [← map_nsmul]
        exact M.hMeasuredSqToT n hAnn
      exact (nsmul_eq_zero_iff_right (by decide : (2 : ℕ) ≠ 0)).mp h2
    · intro hRes0
      by_contra hNotAnn
      have hBigO := M.hMeasuredNontrivBound n hNotAnn
      rcases hBigO.bound with ⟨C, hC⟩
      set C' : ℝ := max C 1
      have hC'Pos : 0 < C' := lt_of_lt_of_le (by norm_num) (le_max_right C 1)
      have hSmall : ∀ᶠ x : ℝ in atTop,
          Real.sqrt x * Real.log (2 * x) / M.piD x < 1 / (2 * C') :=
        M.hPiDGrowth.eventually (Iio_mem_nhds (by positivity))
      have hComb := ((hC.and (M.hAlgTrivSum n hRes0)).and
        (M.hPiDPos.and ((eventually_gt_atTop (1 : ℝ)).and hSmall))).exists
      rcases hComb with ⟨x, ⟨hBound, hSumEq⟩, hPiPos, hx1, hRatio⟩
      have hLogNonneg : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
      have hProdNonneg : 0 ≤ Real.sqrt x * Real.log (2 * x) :=
        mul_nonneg (Real.sqrt_nonneg x) hLogNonneg
      have hNormEq : ‖M.charSum n x‖ = M.piD x := by
        rw [hSumEq, Complex.norm_real, Real.norm_of_nonneg hPiPos.le]
      have hNormProd : ‖Real.sqrt x * Real.log (2 * x)‖ = Real.sqrt x * Real.log (2 * x) :=
        Real.norm_of_nonneg hProdNonneg
      rw [hNormEq, hNormProd] at hBound
      have hLeC' : M.piD x ≤ C' * (Real.sqrt x * Real.log (2 * x)) :=
        le_trans hBound (mul_le_mul_of_nonneg_right (le_max_left C 1) hProdNonneg)
      have hLtPi : Real.sqrt x * Real.log (2 * x) < M.piD x / (2 * C') := by
        have h1 := (div_lt_iff₀ hPiPos).mp hRatio
        linarith [show (1 / (2 * C')) * M.piD x = M.piD x / (2 * C') by ring]
      have hFinal : C' * (Real.sqrt x * Real.log (2 * x)) < M.piD x / 2 := by
        have h1 := mul_lt_mul_of_pos_left hLtPi hC'Pos
        have hEq : C' * (M.piD x / (2 * C')) = M.piD x / 2 := by field_simp [hC'Pos.ne']
        linarith
      linarith

/-! ### Theorem 3.6 application: Innermost-arc induction & unified graded-algebra descent -/

private lemma exists_adjacent_arc {q : ℕ} (P : NoncrossingPairing (q + 1)) :
    ∃ k : ℕ, ∃ hk : k + 1 < 2 * (q + 1),
      P.partner ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
  let S : Finset (Fin (2 * (q + 1))) := Finset.univ.filter fun i => i < P.partner i
  have hS_ne : S.Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hNe : P.partner ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := P.hNoFix ⟨0, by omega⟩
    exact lt_of_le_of_ne (Nat.zero_le _) (fun h => hNe (Fin.ext (congrArg Fin.val h.symm)))
  rcases Finset.exists_min_image S (fun i => (P.partner i).1 - i.1) hS_ne with ⟨i₀, hi₀S, hMin⟩
  have hi₀Lt : i₀ < P.partner i₀ := (Finset.mem_filter.mp hi₀S).2
  have hAdj : (P.partner i₀).1 = i₀.1 + 1 := by
    by_contra hNotAdj
    have hjLt : i₀.1 + 1 < (P.partner i₀).1 := by
      have : i₀.1 < (P.partner i₀).1 := hi₀Lt
      omega
    let j : Fin (2 * (q + 1)) := ⟨i₀.1 + 1, by omega⟩
    have hi₀j : i₀ < j := by show i₀.1 < i₀.1 + 1; omega
    have hjPi₀ : j < P.partner i₀ := hjLt
    have hPjLt : P.partner j < P.partner i₀ := P.hNoncross i₀ j hi₀j hjPi₀
    have hi₀Pj : i₀ < P.partner j := by
      by_contra hLe
      push Not at hLe
      have hNe : P.partner j ≠ i₀ := by
        intro hEq
        have h1 : j = P.partner i₀ := by rw [← hEq, P.hInvol]
        exact (ne_of_lt hjPi₀) h1
      have hLt : P.partner j < i₀ := lt_of_le_of_ne hLe hNe
      have hCross := P.hNoncross (P.partner j) i₀ hLt (by rw [P.hInvol]; exact hi₀j)
      rw [P.hInvol] at hCross
      exact (not_lt.mpr hCross.le) hjPi₀
    rcases lt_or_gt_of_ne (P.hNoFix j).symm with hLeft | hRight
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLeft⟩
      have hLeMin := hMin j hjS
      have : (P.partner j).1 < (P.partner i₀).1 := hPjLt
      have : i₀.1 < j.1 := hi₀j
      omega
    · have hPjS : P.partner j ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [P.hInvol]; exact hRight
      have hLeMin := hMin (P.partner j) hPjS
      rw [P.hInvol] at hLeMin
      have : j.1 < (P.partner i₀).1 := hjPi₀
      have : i₀.1 < (P.partner j).1 := hi₀Pj
      omega
  refine ⟨i₀.1, by omega, Fin.ext hAdj⟩

private def skipPairEmb {q : ℕ} (k : ℕ) (_hk : k + 1 < 2 * (q + 1)) :
    Fin (2 * q) → Fin (2 * (q + 1)) :=
  fun m => if h : m.1 < k then ⟨m.1, by omega⟩ else ⟨m.1 + 2, by omega⟩

private lemma skipPairEmb_strictMono {q : ℕ} (k : ℕ) (hk : k + 1 < 2 * (q + 1)) :
    StrictMono (skipPairEmb (q := q) k hk) := by
  intro a b hab
  show (skipPairEmb k hk a).1 < (skipPairEmb k hk b).1
  unfold skipPairEmb
  have : a.1 < b.1 := hab
  split_ifs <;> dsimp <;> omega

private lemma skipPairEmb_ne_k {q : ℕ} (k : ℕ) (hk : k + 1 < 2 * (q + 1)) (m : Fin (2 * q)) :
    (skipPairEmb k hk m).1 ≠ k ∧ (skipPairEmb k hk m).1 ≠ k + 1 := by
  unfold skipPairEmb
  split_ifs <;> dsimp <;> omega

private def skipPairInv {q : ℕ} (k : ℕ) (_hk : k + 1 < 2 * (q + 1)) (i : Fin (2 * (q + 1)))
    (_h1 : i.1 ≠ k) (_h2 : i.1 ≠ k + 1) : Fin (2 * q) :=
  if h : i.1 < k then ⟨i.1, by omega⟩ else ⟨i.1 - 2, by omega⟩

private lemma skipPairEmb_inv {q : ℕ} (k : ℕ) (hk : k + 1 < 2 * (q + 1)) (i : Fin (2 * (q + 1)))
    (h1 : i.1 ≠ k) (h2 : i.1 ≠ k + 1) :
    skipPairEmb k hk (skipPairInv k hk i h1 h2) = i := by
  apply Fin.ext
  by_cases hlt : i.1 < k
  · simp [skipPairEmb, skipPairInv, hlt]
  · have hlt2 : ¬ (i.1 - 2 < k) := by omega
    simp only [skipPairEmb, skipPairInv, hlt, hlt2, ↓reduceDIte]
    omega

private lemma skipPairInv_emb {q : ℕ} (k : ℕ) (hk : k + 1 < 2 * (q + 1)) (m : Fin (2 * q)) :
    skipPairInv k hk (skipPairEmb k hk m) (skipPairEmb_ne_k k hk m).1
      (skipPairEmb_ne_k k hk m).2 = m := by
  apply Fin.ext
  by_cases hlt : m.1 < k
  · simp [skipPairEmb, skipPairInv, hlt]
  · have hlt2 : ¬ (m.1 + 2 < k) := by omega
    simp only [skipPairEmb, skipPairInv, hlt, hlt2, ↓reduceDIte]
    omega

private lemma contractPairing_ne {q : ℕ} (P : NoncrossingPairing (q + 1))
    (k : ℕ) (hk : k + 1 < 2 * (q + 1))
    (hArc : P.partner ⟨k, by omega⟩ = ⟨k + 1, hk⟩) (m : Fin (2 * q)) :
    (P.partner (skipPairEmb k hk m)).1 ≠ k ∧ (P.partner (skipPairEmb k hk m)).1 ≠ k + 1 := by
  refine ⟨?_, ?_⟩
  · intro hEq
    have h1 : P.partner (skipPairEmb k hk m) = ⟨k, by omega⟩ := Fin.ext hEq
    have h2 := congrArg P.partner h1
    rw [P.hInvol, hArc] at h2
    exact (skipPairEmb_ne_k k hk m).2 (congrArg Fin.val h2)
  · intro hEq
    have h1 : P.partner (skipPairEmb k hk m) = ⟨k + 1, hk⟩ := Fin.ext hEq
    have h2 := congrArg P.partner h1
    rw [P.hInvol, ← hArc, P.hInvol] at h2
    exact (skipPairEmb_ne_k k hk m).1 (congrArg Fin.val h2)

private def contractPairing {q : ℕ} (P : NoncrossingPairing (q + 1))
    (k : ℕ) (hk : k + 1 < 2 * (q + 1))
    (hArc : P.partner ⟨k, by omega⟩ = ⟨k + 1, hk⟩) : NoncrossingPairing q where
  partner m :=
    skipPairInv k hk (P.partner (skipPairEmb k hk m))
      (contractPairing_ne P k hk hArc m).1 (contractPairing_ne P k hk hArc m).2
  hInvol m := by
    have hEmb := skipPairEmb_inv k hk (P.partner (skipPairEmb k hk m))
      (contractPairing_ne P k hk hArc m).1 (contractPairing_ne P k hk hArc m).2
    simp only [hEmb, P.hInvol]
    exact skipPairInv_emb k hk m
  hNoFix m hEq := by
    have hEmb := congrArg (skipPairEmb k hk) hEq
    rw [skipPairEmb_inv] at hEmb
    exact P.hNoFix (skipPairEmb k hk m) hEmb
  hNoncross i j hij hjPi := by
    have hMono := skipPairEmb_strictMono (q := q) k hk
    have h1 : skipPairEmb k hk i < skipPairEmb k hk j := hMono hij
    have h2 : skipPairEmb k hk j < P.partner (skipPairEmb k hk i) := by
      simpa [skipPairEmb_inv] using hMono hjPi
    have h3 := P.hNoncross (skipPairEmb k hk i) (skipPairEmb k hk j) h1 h2
    rw [← hMono.lt_iff_lt]
    simpa [skipPairEmb_inv] using h3

private lemma contractPairing_partner_emb {q : ℕ} (P : NoncrossingPairing (q + 1))
    (k : ℕ) (hk : k + 1 < 2 * (q + 1))
    (hArc : P.partner ⟨k, by omega⟩ = ⟨k + 1, hk⟩) (m : Fin (2 * q)) :
    skipPairEmb k hk ((contractPairing P k hk hArc).partner m) =
      P.partner (skipPairEmb k hk m) :=
  skipPairEmb_inv k hk (P.partner (skipPairEmb k hk m))
    (contractPairing_ne P k hk hArc m).1 (contractPairing_ne P k hk hArc m).2

private def splitWordEquiv {q : ℕ} (k : ℕ) (hk : k + 1 < 2 * (q + 1)) :
    (Fin (2 * (q + 1)) → Fin 2) ≃ (Fin (2 * q) → Fin 2) × (Fin 2 × Fin 2) where
  toFun w := (fun m => w (skipPairEmb k hk m), (w ⟨k, by omega⟩, w ⟨k + 1, hk⟩))
  invFun p i :=
    if h1 : i.1 = k then p.2.1
    else if h2 : i.1 = k + 1 then p.2.2
    else p.1 (skipPairInv k hk i h1 h2)
  left_inv w := by
    funext i
    by_cases h1 : i.1 = k
    · simp only [h1, ↓reduceDIte]
      exact congrArg w (Fin.ext h1.symm)
    · by_cases h2 : i.1 = k + 1
      · have hNe : ¬ (k + 1 = k) := by omega
        simp only [h2, hNe, ↓reduceDIte]
        apply congrArg w
        exact Fin.ext h2.symm
      · simp only [h1, h2, ↓reduceDIte]
        rw [skipPairEmb_inv]
  right_inv p := by
    rcases p with ⟨w', a, b⟩
    apply Prod.ext
    · funext m
      have hNe := skipPairEmb_ne_k k hk m
      simp only [hNe.1, hNe.2, ↓reduceDIte, skipPairInv_emb]
    · apply Prod.ext
      · simp
      · simp

private lemma altTensor_split {q : ℕ} (P : NoncrossingPairing (q + 1))
    (k : ℕ) (hk : k + 1 < 2 * (q + 1))
    (hArc : P.partner ⟨k, by omega⟩ = ⟨k + 1, hk⟩)
    (w' : Fin (2 * q) → Fin 2) (a b : Fin 2) :
    P.altTensor ((splitWordEquiv k hk).symm (w', (a, b))) =
      alt2Form a b * (contractPairing P k hk hArc).altTensor w' := by
  set w := (splitWordEquiv k hk).symm (w', (a, b))
  have hwk : w ⟨k, by omega⟩ = a := by simp [w, splitWordEquiv]
  have hwk1 : w ⟨k + 1, hk⟩ = b := by
    simp [w, splitWordEquiv]
  have hwEmb : ∀ m : Fin (2 * q), w (skipPairEmb k hk m) = w' m := fun m => by
    have hNe := skipPairEmb_ne_k k hk m
    simp [w, splitWordEquiv, hNe.1, hNe.2, skipPairInv_emb]
  let f : Fin (2 * (q + 1)) → ℚ := fun i =>
    if i < P.partner i then alt2Form (w i) (w (P.partner i)) else 1
  have hPair : f ⟨k, by omega⟩ * f ⟨k + 1, hk⟩ = alt2Form a b := by
    have hNotLt : ¬ (⟨k + 1, hk⟩ : Fin (2 * (q + 1))) < P.partner ⟨k + 1, hk⟩ := by
      have hBack : P.partner ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by rw [← hArc, P.hInvol]
      rw [hBack]
      intro h
      have hNat : k + 1 < k := h
      omega
    simp only [f, hNotLt, ↓reduceIte, hArc, hwk, hwk1, mul_one]
    have hLt' : (⟨k, by omega⟩ : Fin (2 * (q + 1))) < ⟨k + 1, hk⟩ := by show k < k + 1; omega
    simp only [hLt', ↓reduceIte]
  let S : Finset (Fin (2 * (q + 1))) := {⟨k, by omega⟩, ⟨k + 1, hk⟩}
  have hNePair : (⟨k, by omega⟩ : Fin (2 * (q + 1))) ≠ ⟨k + 1, hk⟩ := by
    intro h
    have h1 : k = k + 1 := congrArg Fin.val h
    omega
  have hProdSplit : (∏ i : Fin (2 * (q + 1)), f i) =
      (∏ i ∈ S, f i) * (∏ i ∈ Finset.univ \ S, f i) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hProdS : (∏ i ∈ S, f i) = alt2Form a b := by
    rw [Finset.prod_pair hNePair]; exact hPair
  have hProdRest : (∏ i ∈ Finset.univ \ S, f i) = (contractPairing P k hk hArc).altTensor w' := by
    refine (Finset.prod_bij (fun (m : Fin (2 * q)) _ => skipPairEmb k hk m) ?_ ?_ ?_ ?_).symm
    · intro m _
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨fun h => (skipPairEmb_ne_k k hk m).1 (congrArg Fin.val h),
        fun h => (skipPairEmb_ne_k k hk m).2 (congrArg Fin.val h)⟩
    · intro m₁ _ m₂ _ hEq
      exact (skipPairEmb_strictMono k hk).injective hEq
    · intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hi
      have h1 : i.1 ≠ k := fun h => hi.1 (Fin.ext h)
      have h2 : i.1 ≠ k + 1 := fun h => hi.2 (Fin.ext h)
      exact ⟨skipPairInv k hk i h1 h2, Finset.mem_univ _, skipPairEmb_inv k hk i h1 h2⟩
    · intro m _
      simp only [f]
      have hMono := skipPairEmb_strictMono (q := q) k hk
      have hP := contractPairing_partner_emb P k hk hArc m
      rw [← hP, hwEmb m, hwEmb ((contractPairing P k hk hArc).partner m)]
      by_cases hLt : m < (contractPairing P k hk hArc).partner m
      · simp only [hLt, hMono hLt, ↓reduceIte]
      · have hNotM : ¬ skipPairEmb k hk m < skipPairEmb k hk ((contractPairing P k hk hArc).partner m) :=
          fun h => hLt (hMono.lt_iff_lt.mp h)
        simp only [hLt, hNotM, ↓reduceIte]
  change (∏ i : Fin (2 * (q + 1)), f i) = alt2Form a b * (contractPairing P k hk hArc).altTensor w'
  rw [hProdSplit, hProdS, hProdRest]

private lemma list_ofFn_prod_skip_pair {A : Type*} [Monoid A] {q : ℕ}
    (k : ℕ) (hk : k + 1 < 2 * (q + 1)) (g : Fin (2 * (q + 1)) → A) :
    (List.ofFn g).prod =
      ((List.ofFn (fun i : Fin k => g ⟨i.1, by omega⟩)).prod *
        (g ⟨k, by omega⟩ * g ⟨k + 1, hk⟩)) *
      (List.ofFn (fun i : Fin (2 * q - k) => g ⟨k + 2 + i.1, by omega⟩)).prod ∧
    (List.ofFn (fun m : Fin (2 * q) => g (skipPairEmb k hk m))).prod =
      (List.ofFn (fun i : Fin k => g ⟨i.1, by omega⟩)).prod *
      (List.ofFn (fun i : Fin (2 * q - k) => g ⟨k + 2 + i.1, by omega⟩)).prod := by
  have hTakeDrop1 : List.ofFn g =
      List.ofFn (fun i : Fin k => g ⟨i.1, by omega⟩) ++
      [g ⟨k, by omega⟩, g ⟨k + 1, hk⟩] ++
      List.ofFn (fun i : Fin (2 * q - k) => g ⟨k + 2 + i.1, by omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      by_cases hlt : i < k
      · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_ofFn]
      · by_cases hlt2 : i < k + 2
        · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
          have hOff : i - (List.ofFn (fun j : Fin k => g ⟨j.1, by omega⟩)).length = 0 ∨
              i - (List.ofFn (fun j : Fin k => g ⟨j.1, by omega⟩)).length = 1 := by
            simp; omega
          rcases hOff with h0 | h1
          · simp only [h0, List.getElem_cons_zero]
            have hik : i = k := by simp at h0; omega
            congr 1; exact Fin.ext hik
          · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]
            have hik : i = k + 1 := by simp at h1; omega
            congr 1; exact Fin.ext hik
        · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          congr 1; apply Fin.ext; simp; omega
  have hTakeDrop2 : List.ofFn (fun m : Fin (2 * q) => g (skipPairEmb k hk m)) =
      List.ofFn (fun i : Fin k => g ⟨i.1, by omega⟩) ++
      List.ofFn (fun i : Fin (2 * q - k) => g ⟨k + 2 + i.1, by omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      by_cases hlt : i < k
      · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
        unfold skipPairEmb; simp [hlt]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        unfold skipPairEmb; simp only [hlt, ↓reduceDIte]
        congr 1; apply Fin.ext; simp; omega
  constructor
  · rw [hTakeDrop1, List.prod_append, List.prod_append, List.prod_cons, List.prod_singleton]
  · rw [hTakeDrop2, List.prod_append]

private lemma cupTensor_altTensor_prod (L : LabeledCopyRealizationContext) :
    ∀ (q : ℕ) (gen : Fin (2 * q) → Fin 2 → L.A),
      (∀ i j : Fin (2 * q), i < j →
        gen i 0 * gen j 1 - gen i 1 * gen j 0 ∈ L.deg2Lefschetz) →
      ∀ (P : NoncrossingPairing q),
        ∃ ys : Fin q → L.A, (∀ k : Fin q, ys k ∈ L.deg2Lefschetz) ∧
          L.cupTensor q gen P.altTensor = (List.ofFn ys).prod := by
  intro q
  induction q with
  | zero =>
    intro gen _ P
    refine ⟨Fin.elim0, fun k => Fin.elim0 k, ?_⟩
    simp only [LabeledCopyRealizationContext.cupTensor, List.ofFn_zero, List.prod_nil]
    have hUniv : (Finset.univ : Finset (Fin 0 → Fin 2)) = {Fin.elim0} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    change (∑ w : Fin 0 → Fin 2, P.altTensor w • (List.ofFn fun i : Fin 0 => gen i (w i)).prod) = 1
    rw [hUniv, Finset.sum_singleton]
    simp [NoncrossingPairing.altTensor]
  | succ q ih =>
    intro gen hPairLef P
    rcases exists_adjacent_arc P with ⟨k, hk, hArc⟩
    let P' := contractPairing P k hk hArc
    let gen' : Fin (2 * q) → Fin 2 → L.A := fun m a => gen (skipPairEmb k hk m) a
    have hPairLef' : ∀ i j : Fin (2 * q), i < j →
        gen' i 0 * gen' j 1 - gen' i 1 * gen' j 0 ∈ L.deg2Lefschetz := fun i j hij =>
      hPairLef _ _ (skipPairEmb_strictMono k hk hij)
    rcases ih gen' hPairLef' P' with ⟨ys', hys'Mem, hys'Eq⟩
    let ω : L.A := gen ⟨k, by omega⟩ 0 * gen ⟨k + 1, hk⟩ 1 -
      gen ⟨k, by omega⟩ 1 * gen ⟨k + 1, hk⟩ 0
    have hωMem : ω ∈ L.deg2Lefschetz := hPairLef ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by show k < k + 1; omega)
    refine ⟨Fin.cons ω ys', fun t => Fin.cases hωMem hys'Mem t, ?_⟩
    rw [List.ofFn_succ, Fin.cons_zero, List.prod_cons]
    simp only [Fin.cons_succ]
    rw [← hys'Eq]
    change (∑ w : Fin (2 * (q + 1)) → Fin 2,
        P.altTensor w • (List.ofFn fun i => gen i (w i)).prod) =
      ω * (∑ w' : Fin (2 * q) → Fin 2,
        P'.altTensor w' • (List.ofFn fun m => gen' m (w' m)).prod)
    rw [← (splitWordEquiv k hk).symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [Fintype.sum_prod_type]
    have hFin2 : ∀ f : Fin 2 → L.A, (∑ a : Fin 2, f a) = f 0 + f 1 := fun f => Fin.sum_univ_two f
    simp only [hFin2]
    have hSplitProd : ∀ a b : Fin 2,
        (List.ofFn fun i => gen i ((splitWordEquiv k hk).symm (w', (a, b)) i)).prod =
          ((List.ofFn (fun i : Fin k => gen ⟨i.1, by omega⟩ (w' ⟨i.1, by omega⟩))).prod *
            (gen ⟨k, by omega⟩ a * gen ⟨k + 1, hk⟩ b)) *
          (List.ofFn (fun i : Fin (2 * q - k) =>
            gen ⟨k + 2 + i.1, by omega⟩ (w' ⟨k + i.1, by omega⟩))).prod := by
      intro a b
      have hL := (list_ofFn_prod_skip_pair k hk
        (fun i => gen i ((splitWordEquiv k hk).symm (w', (a, b)) i))).1
      rw [hL]
      have hA : (splitWordEquiv k hk).symm (w', (a, b)) ⟨k, by omega⟩ = a := by
        simp [splitWordEquiv]
      have hB : (splitWordEquiv k hk).symm (w', (a, b)) ⟨k + 1, hk⟩ = b := by
        simp [splitWordEquiv]
      have hPre : ∀ i : Fin k,
          (splitWordEquiv k hk).symm (w', (a, b)) ⟨i.1, by omega⟩ = w' ⟨i.1, by omega⟩ := by
        intro i
        have h1 : i.1 ≠ k := by omega
        have h2 : i.1 ≠ k + 1 := by omega
        simp [splitWordEquiv, h1, h2, skipPairInv, i.2]
      have hPost : ∀ i : Fin (2 * q - k),
          (splitWordEquiv k hk).symm (w', (a, b)) ⟨k + 2 + i.1, by omega⟩ =
            w' ⟨k + i.1, by omega⟩ := by
        intro i
        have h1 : k + 2 + i.1 ≠ k := by omega
        have h2 : k + 2 + i.1 ≠ k + 1 := by omega
        have h3 : ¬ (k + 2 + i.1 < k) := by omega
        have hStep : (splitWordEquiv k hk).symm (w', (a, b)) ⟨k + 2 + i.1, by omega⟩ =
            w' (skipPairInv k hk ⟨k + 2 + i.1, by omega⟩ h1 h2) := by
          simp [splitWordEquiv, h1, h2]
        rw [hStep]
        congr 1; apply Fin.ext; simp [skipPairInv, h3]; omega
      simp only [hA, hB, hPre, hPost]
    have hRestProd :
        (List.ofFn fun m : Fin (2 * q) => gen' m (w' m)).prod =
          (List.ofFn (fun i : Fin k => gen ⟨i.1, by omega⟩ (w' ⟨i.1, by omega⟩))).prod *
          (List.ofFn (fun i : Fin (2 * q - k) =>
            gen ⟨k + 2 + i.1, by omega⟩ (w' ⟨k + i.1, by omega⟩))).prod := by
      have hL := (list_ofFn_prod_skip_pair k hk
        (fun i => gen i ((splitWordEquiv k hk).symm (w', (0, 0)) i))).2
      have hEq1 : (fun m : Fin (2 * q) => gen (skipPairEmb k hk m)
          ((splitWordEquiv k hk).symm (w', (0, 0)) (skipPairEmb k hk m))) =
          (fun m : Fin (2 * q) => gen' m (w' m)) := by
        funext m
        have hNe := skipPairEmb_ne_k k hk m
        simp [gen', splitWordEquiv, hNe.1, hNe.2, skipPairInv_emb]
      have hPre : ∀ i : Fin k,
          (splitWordEquiv k hk).symm (w', (0, 0)) ⟨i.1, by omega⟩ = w' ⟨i.1, by omega⟩ := by
        intro i
        have h1 : i.1 ≠ k := by omega
        have h2 : i.1 ≠ k + 1 := by omega
        simp [splitWordEquiv, h1, h2, skipPairInv, i.2]
      have hPost : ∀ i : Fin (2 * q - k),
          (splitWordEquiv k hk).symm (w', (0, 0)) ⟨k + 2 + i.1, by omega⟩ =
            w' ⟨k + i.1, by omega⟩ := by
        intro i
        have h1 : k + 2 + i.1 ≠ k := by omega
        have h2 : k + 2 + i.1 ≠ k + 1 := by omega
        have h3 : ¬ (k + 2 + i.1 < k) := by omega
        have hStep : (splitWordEquiv k hk).symm (w', (0, 0)) ⟨k + 2 + i.1, by omega⟩ =
            w' (skipPairInv k hk ⟨k + 2 + i.1, by omega⟩ h1 h2) := by
          simp [splitWordEquiv, h1, h2]
        rw [hStep]
        congr 1; apply Fin.ext; simp [skipPairInv, h3]; omega
      rw [← hEq1, hL]
      simp only [hPre, hPost]
    set Lpre := (List.ofFn (fun i : Fin k => gen ⟨i.1, by omega⟩ (w' ⟨i.1, by omega⟩))).prod
    set Lpost := (List.ofFn (fun i : Fin (2 * q - k) =>
      gen ⟨k + 2 + i.1, by omega⟩ (w' ⟨k + i.1, by omega⟩))).prod
    rw [hSplitProd 0 0, hSplitProd 0 1, hSplitProd 1 0, hSplitProd 1 1, hRestProd]
    rw [altTensor_split P k hk hArc w' 0 0, altTensor_split P k hk hArc w' 0 1,
        altTensor_split P k hk hArc w' 1 0, altTensor_split P k hk hArc w' 1 1]
    have hAlt00 : alt2Form 0 0 = 0 := by decide
    have hAlt01 : alt2Form 0 1 = 1 := by decide
    have hAlt10 : alt2Form 1 0 = -1 := by decide
    have hAlt11 : alt2Form 1 1 = 0 := by decide
    rw [hAlt00, hAlt01, hAlt10, hAlt11]
    simp only [zero_mul, zero_smul, zero_add, add_zero, one_mul, neg_one_mul, neg_smul,
      mul_smul_comm]
    rw [← sub_eq_add_neg, ← smul_sub, ← sub_mul, ← mul_sub]
    have hCent : Lpre * ω = ω * Lpre := (L.hDeg2Central ω hωMem Lpre).symm
    change P'.altTensor w' • (Lpre * ω * Lpost) = P'.altTensor w' • (ω * (Lpre * Lpost))
    rw [hCent, mul_assoc]

private lemma prod_deg2_mem_algY (D : LabeledCopyDescentContext) :
    ∀ (q : ℕ) (ys : Fin q → D.A), (∀ k : Fin q, ys k ∈ D.deg2Lefschetz) →
      ∃ hMem : (List.ofFn ys).prod ∈ D.H (2 * q),
        (⟨(List.ofFn ys).prod, hMem⟩ : D.H (2 * q)) ∈ D.AlgY (2 * q) := by
  intro q
  induction q with
  | zero =>
    intro _ _
    refine ⟨by simpa using D.hOne, ?_⟩
    simpa using D.hUnitAlg
  | succ q ih =>
    intro ys hys
    rcases ih (fun i => ys i.succ) (fun i => hys i.succ) with ⟨hTailH, hTailAlg⟩
    have hHeadAlg := D.hDeg2Alg (ys 0) (hys 0)
    have hProdAlg := D.hAlgMul ⟨ys 0, D.hDeg2Sub (hys 0)⟩ hHeadAlg
      ⟨(List.ofFn fun i : Fin q => ys i.succ).prod, hTailH⟩ hTailAlg
    have hDeg : 2 + 2 * q = 2 * (q + 1) := by omega
    have hMem : (List.ofFn ys).prod ∈ D.H (2 * (q + 1)) := by
      rw [List.ofFn_succ, List.prod_cons]
      exact hDeg ▸ D.hMul _ (D.hDeg2Sub (hys 0)) _ hTailH
    refine ⟨hMem, ?_⟩
    have hCast : ∀ (d₁ d₂ : ℕ) (he : d₁ = d₂) (x : D.A) (hx1 : x ∈ D.H d₁) (hx2 : x ∈ D.H d₂),
        (⟨x, hx1⟩ : D.H d₁) ∈ D.AlgY d₁ → (⟨x, hx2⟩ : D.H d₂) ∈ D.AlgY d₂ := by
      rintro d₁ _ rfl _ _ _ hx; exact hx
    have hEqVal : (List.ofFn ys).prod = ys 0 * (List.ofFn fun i : Fin q => ys i.succ).prod := by
      rw [List.ofFn_succ, List.prod_cons]
    have hAlg2 : (⟨(List.ofFn ys).prod, hEqVal ▸ D.hMul _ (D.hDeg2Sub (hys 0)) _ hTailH⟩ :
        D.H (2 + 2 * q)) ∈ D.AlgY (2 + 2 * q) := by
      convert hProdAlg using 1
      exact Subtype.ext hEqVal
    exact hCast (2 + 2 * q) (2 * (q + 1)) hDeg _ _ hMem hAlg2

private lemma algY_mem_of_eq_val (D : LabeledCopyDescentContext) {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    {x : D.H d₁} {y : D.H d₂} (hxy : x.1 = y.1) (hx : x ∈ D.AlgY d₁) : y ∈ D.AlgY d₂ := by
  subst hd
  have : x = y := Subtype.ext hxy
  rwa [← this]

private lemma cupTensor_inv_mem_algY (D : LabeledCopyDescentContext)
    (hSL2Span : ∀ m : ℕ,
      Submodule.span ℚ (Set.range (fun P : NoncrossingPairing m => P.altTensor)) =
        sl2TensorInvSubspace m)
    (q : ℕ) (ι : D.nonCMIdx q) (T : sl2TensorInvSubspace q) :
    ∃ hMem : D.toLabeledCopyRealizationContext.cupTensor q (D.gen q ι) T.1 ∈ D.H (2 * q),
      (⟨D.toLabeledCopyRealizationContext.cupTensor q (D.gen q ι) T.1, hMem⟩ : D.H (2 * q)) ∈
        D.AlgY (2 * q) := by
  have hTMem : T.1 ∈ Submodule.span ℚ (Set.range (fun P : NoncrossingPairing q => P.altTensor)) := by
    rw [hSL2Span q]; exact T.2
  refine Submodule.span_induction
    (p := fun U _ =>
      ∃ hMem : D.toLabeledCopyRealizationContext.cupTensor q (D.gen q ι) U ∈ D.H (2 * q),
        (⟨D.toLabeledCopyRealizationContext.cupTensor q (D.gen q ι) U, hMem⟩ : D.H (2 * q)) ∈
          D.AlgY (2 * q))
    ?_ ?_ ?_ ?_ hTMem
  · rintro _ ⟨P, rfl⟩
    rcases cupTensor_altTensor_prod D.toLabeledCopyRealizationContext q (D.gen q ι)
      (D.hGenPairLef q ι) P with ⟨ys, hys, hEq⟩
    rcases prod_deg2_mem_algY D q ys hys with ⟨hMem, hAlg⟩
    refine ⟨hEq.symm ▸ hMem, ?_⟩
    exact algY_mem_of_eq_val D rfl hEq.symm hAlg
  · refine ⟨by rw [map_zero]; exact (D.H (2 * q)).zero_mem, ?_⟩
    have h0 : (⟨D.toLabeledCopyRealizationContext.cupTensor q (D.gen q ι) 0,
        by rw [map_zero]; exact (D.H (2 * q)).zero_mem⟩ : D.H (2 * q)) = 0 :=
      Subtype.ext (map_zero _)
    rw [h0]; exact (D.AlgY (2 * q)).zero_mem
  · rintro U V _ _ ⟨hUH, hUAlg⟩ ⟨hVH, hVAlg⟩
    refine ⟨by rw [map_add]; exact (D.H (2 * q)).add_mem hUH hVH, ?_⟩
    have hAdd : (⟨D.toLabeledCopyRealizationContext.cupTensor q (D.gen q ι) (U + V),
        by rw [map_add]; exact (D.H (2 * q)).add_mem hUH hVH⟩ : D.H (2 * q)) =
        ⟨_, hUH⟩ + ⟨_, hVH⟩ := Subtype.ext (map_add _ _ _)
    rw [hAdd]; exact (D.AlgY (2 * q)).add_mem hUAlg hVAlg
  · rintro r U _ ⟨hUH, hUAlg⟩
    refine ⟨by rw [map_smul]; exact (D.H (2 * q)).smul_mem r hUH, ?_⟩
    have hSmul : (⟨D.toLabeledCopyRealizationContext.cupTensor q (D.gen q ι) (r • U),
        by rw [map_smul]; exact (D.H (2 * q)).smul_mem r hUH⟩ : D.H (2 * q)) =
        r • ⟨_, hUH⟩ := Subtype.ext (map_smul _ _ _)
    rw [hSmul]; exact (D.AlgY (2 * q)).smul_mem r hUAlg

private lemma multi_cup_mem_algY (D : LabeledCopyDescentContext)
    (hSL2Span : ∀ m : ℕ,
      Submodule.span ℚ (Set.range (fun P : NoncrossingPairing m => P.altTensor)) =
        sl2TensorInvSubspace m)
    (d₀ : ℕ) :
    ∀ (r : ℕ) (qs : Fin r → ℕ)
      (ι : ∀ i : Fin r, D.nonCMIdx (qs i))
      (Ts : ∀ i : Fin r, sl2TensorInvSubspace (qs i))
      (z : D.H d₀), z ∈ D.AlgY d₀ →
      ∃ hMem : z.1 * (List.ofFn (fun i : Fin r =>
          D.toLabeledCopyRealizationContext.cupTensor (qs i) (D.gen (qs i) (ι i)) (Ts i).1)).prod ∈
          D.H (gradedCupDeg d₀ r qs),
        (⟨z.1 * (List.ofFn (fun i : Fin r =>
          D.toLabeledCopyRealizationContext.cupTensor (qs i) (D.gen (qs i) (ι i)) (Ts i).1)).prod,
          hMem⟩ : D.H (gradedCupDeg d₀ r qs)) ∈ D.AlgY (gradedCupDeg d₀ r qs) := by
  intro r
  induction r with
  | zero =>
    intro qs _ _ z hz
    refine ⟨by simp [gradedCupDeg], ?_⟩
    exact algY_mem_of_eq_val D rfl (by simp) hz
  | succ r ih =>
    intro qs ι Ts z hz
    rcases ih (fun i => qs i.castSucc) (fun i => ι i.castSucc) (fun i => Ts i.castSucc) z hz with
      ⟨hPreH, hPreAlg⟩
    rcases cupTensor_inv_mem_algY D hSL2Span (qs (Fin.last r)) (ι (Fin.last r)) (Ts (Fin.last r)) with
      ⟨hLastH, hLastAlg⟩
    have hMulAlg := D.hAlgMul ⟨_, hPreH⟩ hPreAlg ⟨_, hLastH⟩ hLastAlg
    have hProdEq :
        (z.1 * (List.ofFn (fun i : Fin r =>
          D.toLabeledCopyRealizationContext.cupTensor (qs i.castSucc)
            (D.gen (qs i.castSucc) (ι i.castSucc)) (Ts i.castSucc).1)).prod) *
          D.toLabeledCopyRealizationContext.cupTensor (qs (Fin.last r))
            (D.gen (qs (Fin.last r)) (ι (Fin.last r))) (Ts (Fin.last r)).1 =
        z.1 * (List.ofFn (fun i : Fin (r + 1) =>
          D.toLabeledCopyRealizationContext.cupTensor (qs i) (D.gen (qs i) (ι i)) (Ts i).1)).prod := by
      rw [List.ofFn_succ', List.prod_concat, mul_assoc]
    have hMem : z.1 * (List.ofFn (fun i : Fin (r + 1) =>
        D.toLabeledCopyRealizationContext.cupTensor (qs i) (D.gen (qs i) (ι i)) (Ts i).1)).prod ∈
        D.H (gradedCupDeg d₀ (r + 1) qs) := by
      rw [← hProdEq]
      exact D.hMul _ hPreH _ hLastH
    refine ⟨hMem, algY_mem_of_eq_val D rfl hProdEq hMulAlg⟩

theorem theorem_3_6_labeled_copy_and_basechange_core
    (hSL2Span : ∀ m : ℕ,
      Submodule.span ℚ (Set.range (fun P : NoncrossingPairing m => P.altTensor)) =
        sl2TensorInvSubspace m)
    (D : LabeledCopyDescentContext) :
    (∀ (q : ℕ) (ι : D.nonCMIdx q) (P : NoncrossingPairing q),
      ∃ ys : Fin q → D.A, (∀ k : Fin q, ys k ∈ D.deg2Lefschetz) ∧
        D.toLabeledCopyRealizationContext.cupTensor q (D.gen q ι) P.altTensor =
          (List.ofFn ys).prod) ∧
    D.AlgY (2 * D.j) = ⊤ ∧
    D.rationalCycleSubspace = D.tateSubspace ∧
    (∀ (K : Type) [Field K] [Algebra ℚ K],
      Module.finrank K (TensorProduct ℚ K D.rationalCycleSubspace) =
        Module.finrank ℚ D.tateSubspace) := by
  have hAlt : ∀ (q : ℕ) (ι : D.nonCMIdx q) (P : NoncrossingPairing q),
      ∃ ys : Fin q → D.A, (∀ k : Fin q, ys k ∈ D.deg2Lefschetz) ∧
        D.toLabeledCopyRealizationContext.cupTensor q (D.gen q ι) P.altTensor =
          (List.ofFn ys).prod := fun q ι P =>
    cupTensor_altTensor_prod D.toLabeledCopyRealizationContext q (D.gen q ι) (D.hGenPairLef q ι) P
  have hAlgTop : D.AlgY (2 * D.j) = ⊤ := by
    apply top_unique
    rw [← D.hKunnethSpan]
    refine iSup_le fun a => ?_
    rcases Nat.even_or_odd (a : ℕ) with ⟨p, hp⟩ | hOdd
    · have hp2 : (a : ℕ) = 2 * p := by omega
      have hLt : 2 * p < 2 * D.j + 1 := by omega
      have haEq : a = ⟨2 * p, hLt⟩ := Fin.ext hp2
      rw [haEq]
      refine (D.hEvenKunnethCup p hLt).trans ?_
      rw [Submodule.span_le]
      rintro v ⟨r, qs, ι, Ts, z, hDeg, hzCM, hvEq⟩
      rcases multi_cup_mem_algY D hSL2Span (2 * (D.j - p)) r qs ι Ts z (D.hCMAlg _ hzCM) with
        ⟨hMem, hAlg⟩
      exact algY_mem_of_eq_val D hDeg hvEq.symm hAlg
    · intro v hv
      have hFix := D.hCentralSL2Fix a v hv
      have hNeg : -v = v := by
        rw [hOdd.neg_one_pow] at hFix
        have h1 : (-1 : ℚ) • v = -v := neg_one_smul ℚ v
        rwa [h1] at hFix
      have h2v : (2 : ℚ) • v = 0 := by
        calc
          (2 : ℚ) • v = v + v := by rw [two_smul]
          _ = -v + v := by rw [hNeg]
          _ = 0 := neg_add_cancel v
      have hv0 : v = 0 := (smul_eq_zero.mp h2v).resolve_left (by norm_num)
      rw [hv0]; exact (D.AlgY (2 * D.j)).zero_mem
  have hRatEq : D.rationalCycleSubspace = D.tateSubspace := by
    unfold LabeledCopyDescentContext.rationalCycleSubspace
    apply le_antisymm inf_le_right
    refine le_inf ?_ (le_refl _)
    intro v _
    have hDegNe : (D.deg : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := D.hDegPos; omega)
    refine ⟨((D.deg : ℚ)⁻¹) • D.push v, by rw [hAlgTop]; trivial, ?_⟩
    rw [map_smul, D.hPullPush v, smul_smul, inv_mul_cancel₀ hDegNe, one_smul]
  refine ⟨hAlt, hAlgTop, hRatEq, ?_⟩
  intro K _ _
  let b := Module.finBasis ℚ D.rationalCycleSubspace
  have hbK := b.baseChange K
  rw [Module.finrank_eq_card_basis hbK, Fintype.card_fin, hRatEq]

/-! ### Theorem 3.4 application: Global unitary `H_D`-representation from stabilizer pullbacks -/

private lemma gcr_cocycle_mem (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits) (g : G.H_D)
    (y : G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o) :
    (G.liftRep o ((G.label g) • y))⁻¹ * g * G.liftRep o y ∈
      (G.C.clifford.stab o).comap G.label := by
  show G.label ((G.liftRep o ((G.label g) • y))⁻¹ * g * G.liftRep o y) ∈ G.C.clifford.stab o
  rw [map_mul, map_mul, map_inv, G.hLiftRepLabel, G.hLiftRepLabel]
  have hMk : (QuotientGroup.mk (Quotient.out ((G.label g) • y)) :
      G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o) =
      QuotientGroup.mk (G.label g * Quotient.out y) := by
    rw [QuotientGroup.out_eq']
    change (G.label g) • y = (G.label g) • (QuotientGroup.mk (Quotient.out y) :
      G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o)
    rw [QuotientGroup.out_eq']
  simpa [mul_assoc] using QuotientGroup.eq.mp hMk

private def gcr_cocycle (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits) (g : G.H_D)
    (y : G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o) :
    (G.C.clifford.stab o).comap G.label :=
  ⟨(G.liftRep o ((G.label g) • y))⁻¹ * g * G.liftRep o y, gcr_cocycle_mem G o g y⟩

private lemma gcr_cocycle_one (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits)
    (y : G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o) :
    gcr_cocycle G o 1 y = 1 := by
  apply Subtype.ext
  simp [gcr_cocycle]

private lemma gcr_cocycle_mul (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits) (g₁ g₂ : G.H_D)
    (y : G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o) :
    gcr_cocycle G o (g₁ * g₂) y =
      gcr_cocycle G o g₁ ((G.label g₂) • y) * gcr_cocycle G o g₂ y := by
  apply Subtype.ext
  simp [gcr_cocycle, map_mul, mul_smul, mul_assoc]

private noncomputable def gcr_cmMonomial (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits)
    (s : (G.C.clifford.stab o).comap G.label) : ℂ :=
  ∏ i : Fin G.C.clifford.signTorus.c, (G.cmCoord o i s) ^ (G.C.clifford.nLift o i)

private def gcr_stabLabel (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits) :
    ((G.C.clifford.stab o).comap G.label) →* G.C.clifford.stab o where
  toFun s := ⟨G.label s.1, s.2⟩
  map_one' := Subtype.ext (map_one G.label)
  map_mul' s₁ s₂ := Subtype.ext (map_mul G.label s₁.1 s₂.1)

private lemma gcr_cmMonomial_one (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits) : gcr_cmMonomial G o 1 = 1 := by
  unfold gcr_cmMonomial
  exact Finset.prod_eq_one fun i _ => by rw [map_one, one_zpow]

private lemma gcr_cmMonomial_mul (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits)
    (s₁ s₂ : (G.C.clifford.stab o).comap G.label) :
    gcr_cmMonomial G o (s₁ * s₂) = gcr_cmMonomial G o s₁ * gcr_cmMonomial G o s₂ := by
  unfold gcr_cmMonomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [map_mul, mul_zpow]

private lemma gcr_cmMonomial_unit (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits)
    (s : (G.C.clifford.stab o).comap G.label) :
    gcr_cmMonomial G o s * star (gcr_cmMonomial G o s) = 1 := by
  unfold gcr_cmMonomial
  rw [star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [star_zpow₀, ← mul_zpow]
  have hU : G.cmCoord o i s * star (G.cmCoord o i s) = 1 := by
    rw [mul_comm]; exact G.hCmUnit o i s
  rw [hU, one_zpow]

private abbrev gcr_OrbitIdx (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits) : Type :=
  (G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o) ×
    Fin (G.C.clifford.nonCMDim o) × Fin (G.C.clifford.rhoDim o)

private noncomputable def gcr_orbitMat (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits) (g : G.H_D)
    [DecidableEq (G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o)] :
    Matrix (gcr_OrbitIdx G o) (gcr_OrbitIdx G o) ℂ :=
  fun ⟨y', a', b'⟩ ⟨y, a, b⟩ =>
    if y' = (G.label g) • y then
      let s := gcr_cocycle G o g y
      gcr_cmMonomial G o s *
        (G.nonCMRep o).ρ s a' a *
        (G.C.clifford.rho o).ρ (gcr_stabLabel G o s) b' b
    else 0

private lemma gcr_orbitMat_one (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits)
    [DecidableEq (G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o)] :
    gcr_orbitMat G o 1 = 1 := by
  ext ⟨y', a', b'⟩ ⟨y, a, b⟩
  simp only [gcr_orbitMat, map_one, one_smul, gcr_cocycle_one, gcr_cmMonomial_one, one_mul,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hy : y' = y
  · subst hy
    by_cases ha : a' = a
    · subst ha
      by_cases hb : b' = b <;> simp [hb]
    · simp [ha]
  · simp [hy]

private lemma gcr_orbitMat_mul (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits) (g₁ g₂ : G.H_D)
    [DecidableEq (G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o)]
    [Fintype (G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o)] :
    gcr_orbitMat G o (g₁ * g₂) = gcr_orbitMat G o g₁ * gcr_orbitMat G o g₂ := by
  ext ⟨y'', a'', b''⟩ ⟨y, a, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ((G.label g₂) • y)]
  · simp only [gcr_orbitMat, map_mul, mul_smul]
    split_ifs with hY
    · rw [gcr_cocycle_mul G o g₁ g₂ y]
      set s₁ := gcr_cocycle G o g₁ ((G.label g₂) • y)
      set s₂ := gcr_cocycle G o g₂ y
      rw [gcr_cmMonomial_mul G o s₁ s₂, map_mul, Matrix.mul_apply,
        map_mul (gcr_stabLabel G o), map_mul, Matrix.mul_apply]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
    · simp
  · intro y' _ hy'
    refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => ?_
    simp [gcr_orbitMat, hy']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma gcr_orbitMat_unitary (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits) (g : G.H_D)
    [DecidableEq (G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o)]
    [Fintype (G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o)] :
    gcr_orbitMat G o g * (gcr_orbitMat G o g)ᴴ = 1 := by
  ext ⟨y₁, a₁, b₁⟩ ⟨y₂, a₂, b₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ((G.label g)⁻¹ • y₁)]
  · simp only [gcr_orbitMat, smul_inv_smul, ↓reduceIte]
    by_cases hEq : y₂ = y₁
    · subst hEq
      simp only [↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
      set s := gcr_cocycle G o g ((G.label g)⁻¹ • y₂)
      have hUcm : gcr_cmMonomial G o s * star (gcr_cmMonomial G o s) = 1 :=
        gcr_cmMonomial_unit G o s
      have hUn : ∑ a, (G.nonCMRep o).ρ s a₁ a * star ((G.nonCMRep o).ρ s a₂ a) =
          if a₁ = a₂ then 1 else 0 := by
        have h := congrFun (congrFun ((G.nonCMRep o).hUnitary s) a₁) a₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      have hUr : ∑ b, (G.C.clifford.rho o).ρ (gcr_stabLabel G o s) b₁ b *
            star ((G.C.clifford.rho o).ρ (gcr_stabLabel G o s) b₂ b) =
          if b₁ = b₂ then 1 else 0 := by
        have h := congrFun (congrFun ((G.C.clifford.rho o).hUnitary (gcr_stabLabel G o s)) b₁) b₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      have hFactor :
          (∑ a, ∑ b, (gcr_cmMonomial G o s * (G.nonCMRep o).ρ s a₁ a *
              (G.C.clifford.rho o).ρ (gcr_stabLabel G o s) b₁ b) *
              star (gcr_cmMonomial G o s * (G.nonCMRep o).ρ s a₂ a *
                (G.C.clifford.rho o).ρ (gcr_stabLabel G o s) b₂ b)) =
          (gcr_cmMonomial G o s * star (gcr_cmMonomial G o s)) *
            (∑ a, (G.nonCMRep o).ρ s a₁ a * star ((G.nonCMRep o).ρ s a₂ a)) *
            (∑ b, (G.C.clifford.rho o).ρ (gcr_stabLabel G o s) b₁ b *
              star ((G.C.clifford.rho o).ρ (gcr_stabLabel G o s) b₂ b)) := by
        simp only [star_mul', Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      rw [hFactor, hUcm, one_mul, hUn, hUr]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
    · simp [hEq, Ne.symm hEq]
  · intro y _ hy
    have hNe : y₁ ≠ (G.label g) • y := by
      intro hEq
      apply hy
      rw [hEq, inv_smul_smul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp [gcr_orbitMat, hNe]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma gcr_orbitMat_trace_ret (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits) (v : G.C.complementField.Place) (j : ℕ) (hj : 1 ≤ j)
    [DecidableEq (G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o)]
    [Fintype (G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o)] :
    Matrix.trace (gcr_orbitMat G o ((G.retH v) ^ j)) =
      ∑ y : G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o,
        if hFix : G.C.clifford.fixedCoset o v j y then
          (Matrix.trace (orbitMatrixProd (G.C.clifford.stepH o v) (G.C.clifford.frobLabel v) j y) *
            monomialCharacter (G.C.clifford.nLift o)
              (fun i => orbitScalarProd (fun z => G.C.clifford.stepEH o v z i)
                (G.C.clifford.frobLabel v) j y)) *
          Matrix.trace ((G.C.clifford.rho o).ρ ⟨G.C.clifford.cosetReturn o v j y, hFix⟩)
        else 0 := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hFixIff : y = (G.label ((G.retH v) ^ j)) • y ↔ G.C.clifford.fixedCoset o v j y := by
    rw [map_pow, show G.label (G.retH v) = G.C.clifford.frobLabel v from G.hRetLabel v]
    unfold CliffordOrbitContext.fixedCoset CliffordOrbitContext.cosetReturn
    constructor
    · intro hEq
      have hMk : (QuotientGroup.mk (Quotient.out y) :
          G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o) =
          QuotientGroup.mk ((G.C.clifford.frobLabel v) ^ j * Quotient.out y) := by
        rw [QuotientGroup.out_eq']
        change y = (G.C.clifford.frobLabel v) ^ j • (QuotientGroup.mk (Quotient.out y) :
          G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o)
        rwa [QuotientGroup.out_eq']
      simpa [mul_assoc] using QuotientGroup.eq.mp hMk
    · intro hMem
      have hMk : (QuotientGroup.mk (Quotient.out y) :
          G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o) =
          QuotientGroup.mk ((G.C.clifford.frobLabel v) ^ j * Quotient.out y) :=
        QuotientGroup.eq.mpr (by simpa [mul_assoc] using hMem)
      rw [QuotientGroup.out_eq'] at hMk
      change y = (G.C.clifford.frobLabel v) ^ j • (QuotientGroup.mk (Quotient.out y) :
        G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o) at hMk
      rwa [QuotientGroup.out_eq'] at hMk
  by_cases hFix : G.C.clifford.fixedCoset o v j y
  · have hyEq : y = (G.label ((G.retH v) ^ j)) • y := hFixIff.mpr hFix
    rw [dite_eq_left hFix]
    simp only [gcr_orbitMat, ite_eq_left hyEq]
    have hCocEq : gcr_cocycle G o ((G.retH v) ^ j) y =
        ⟨(G.liftRep o y)⁻¹ * (G.retH v) ^ j * G.liftRep o y, by
          show G.label _ ∈ G.C.clifford.stab o
          simp only [map_mul, map_inv, map_pow, G.hLiftRepLabel]
          rw [show G.label (G.retH v) = G.C.clifford.frobLabel v from G.hRetLabel v]
          exact hFix⟩ := by
      apply Subtype.ext
      change (G.liftRep o ((G.label ((G.retH v) ^ j)) • y))⁻¹ * (G.retH v) ^ j * G.liftRep o y =
        (G.liftRep o y)⁻¹ * (G.retH v) ^ j * G.liftRep o y
      rw [← hyEq]
    have hStepH : orbitMatrixProd (G.C.clifford.stepH o v) (G.C.clifford.frobLabel v) j y =
        (G.nonCMRep o).ρ (gcr_cocycle G o ((G.retH v) ^ j) y) := by
      rw [G.hStepHBind o v j hj y hFix]
      congr 1
      exact hCocEq.symm
    have hStepEH : monomialCharacter (G.C.clifford.nLift o)
        (fun i => orbitScalarProd (fun z => G.C.clifford.stepEH o v z i)
          (G.C.clifford.frobLabel v) j y) =
        gcr_cmMonomial G o (gcr_cocycle G o ((G.retH v) ^ j) y) := by
      unfold monomialCharacter gcr_cmMonomial
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only
      rw [G.hStepEHBind o v j hj y hFix i, hCocEq]
      rfl
    have hRhoArg : gcr_stabLabel G o (gcr_cocycle G o ((G.retH v) ^ j) y) =
        ⟨G.C.clifford.cosetReturn o v j y, hFix⟩ := by
      apply Subtype.ext
      change G.label (gcr_cocycle G o ((G.retH v) ^ j) y).1 =
        (Quotient.out y)⁻¹ * (G.C.clifford.frobLabel v) ^ j * Quotient.out y
      rw [hCocEq]
      simp only [map_mul, map_inv, map_pow, G.hLiftRepLabel]
      rw [show G.label (G.retH v) = G.C.clifford.frobLabel v from G.hRetLabel v]
    rw [hStepH, hStepEH, ← hRhoArg]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  · have hyNe : y ≠ (G.label ((G.retH v) ^ j)) • y := fun h => hFix (hFixIff.mp h)
    rw [dite_eq_right hFix]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    exact ite_eq_right_iff.mpr fun hEq => absurd hEq hyNe

private lemma gcr_orbitFixed_finrank (G : GlobalCliffordRepContext)
    (o : Fin G.C.clifford.numOrbits)
    [DecidableEq (G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o)]
    [Fintype (G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o)] :
    let W : Submodule ℂ (gcr_OrbitIdx G o → ℂ) :=
      { carrier := {w | ∀ g : G.H_D, gcr_orbitMat G o g *ᵥ w = w}
        add_mem' := fun ha hb g => by rw [Matrix.mulVec_add, ha g, hb g]
        zero_mem' := fun g => Matrix.mulVec_zero _
        smul_mem' := fun r _ ha g => by rw [Matrix.mulVec_smul, ha g] }
    Module.finrank ℂ W =
      if G.C.clifford.isTrivialBType o then
        Module.finrank ℂ (G.C.clifford.rho o).fixedSubspace
      else 0 := by
  intro W
  -- Step 1: Frobenius reciprocity on `gcr_orbitMat`: `W ≃ₗ[ℂ] StabFixed`
  let StabFixed : Submodule ℂ (Fin (G.C.clifford.nonCMDim o) × Fin (G.C.clifford.rhoDim o) → ℂ) :=
    { carrier := {u | ∀ s : (G.C.clifford.stab o).comap G.label,
        ∀ a' b', (∑ a, ∑ b, (gcr_cmMonomial G o s * (G.nonCMRep o).ρ s a' a *
          (G.C.clifford.rho o).ρ (gcr_stabLabel G o s) b' b) * u (a, b)) = u (a', b')}
      add_mem' := fun hu hv s a' b' => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu s a' b', hv s a' b']
      zero_mem' := fun _ _ _ => by simp
      smul_mem' := fun r u hu s a' b' => by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc
          ∑ a, ∑ b, (gcr_cmMonomial G o s * (G.nonCMRep o).ρ s a' a *
              (G.C.clifford.rho o).ρ (gcr_stabLabel G o s) b' b) * (r * u (a, b))
              = r * ∑ a, ∑ b, (gcr_cmMonomial G o s * (G.nonCMRep o).ρ s a' a *
                  (G.C.clifford.rho o).ρ (gcr_stabLabel G o s) b' b) * u (a, b) := by
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          _ = r * u (a', b') := by rw [hu s a' b'] }
  have hApply : ∀ (g : G.H_D) (w : gcr_OrbitIdx G o → ℂ)
      (y' : G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o) a' b',
      (gcr_orbitMat G o g *ᵥ w) (y', a', b') =
        let s := gcr_cocycle G o g ((G.label g)⁻¹ • y')
        ∑ a, ∑ b, (gcr_cmMonomial G o s * (G.nonCMRep o).ρ s a' a *
          (G.C.clifford.rho o).ρ (gcr_stabLabel G o s) b' b) * w ((G.label g)⁻¹ • y', a, b) := by
    intro g w y' a' b'
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ((G.label g)⁻¹ • y')]
    · simp [gcr_orbitMat]
    · intro y _ hy
      have hNe : y' ≠ (G.label g) • y := fun h => hy (by rw [h, inv_smul_smul])
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      simp [gcr_orbitMat, hNe]
    · intro h; exact absurd (Finset.mem_univ _) h
  let y0 : G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o := QuotientGroup.mk 1
  have hOut1Mem : Quotient.out y0 ∈ G.C.clifford.stab o := by
    have hMk : (QuotientGroup.mk (1 : G.C.clifford.signTorus.GD) :
        G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o) =
        QuotientGroup.mk (Quotient.out y0) := (QuotientGroup.out_eq' y0).symm
    simpa using QuotientGroup.eq.mp hMk
  have hSmulY0 : ∀ d : G.C.clifford.signTorus.GD, d ∈ G.C.clifford.stab o → d • y0 = y0 := by
    intro d hd
    change (QuotientGroup.mk (d * 1) : G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o) =
      QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq]
    simpa using (G.C.clifford.stab o).inv_mem hd
  have hConst : ∀ w ∈ W, ∀ y a b, w (y, a, b) = w (y0, a, b) := by
    intro w hw y a b
    let g : G.H_D := G.liftRep o y * (G.liftRep o y0)⁻¹
    have hLab : (G.label g) • y0 = y := by
      rw [map_mul, map_inv, G.hLiftRepLabel, G.hLiftRepLabel, mul_smul,
        hSmulY0 _ ((G.C.clifford.stab o).inv_mem hOut1Mem)]
      change (QuotientGroup.mk (Quotient.out y * 1) :
        G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o) = y
      rw [mul_one, QuotientGroup.out_eq']
    have hInvY : (G.label g)⁻¹ • y = y0 := by rw [← hLab, inv_smul_smul]
    have hCoc1 : gcr_cocycle G o g ((G.label g)⁻¹ • y) = 1 := by
      apply Subtype.ext
      rw [hInvY]
      dsimp only [gcr_cocycle]
      rw [hLab]
      simp [g]
    have hEv := congrFun (hw g) (y, a, b)
    rw [hApply, hCoc1, hInvY] at hEv
    dsimp only at hEv
    rw [gcr_cmMonomial_one, map_one, map_one, map_one] at hEv
    have hSum : (∑ a', ∑ b', (1 * (1 : Matrix (Fin (G.C.clifford.nonCMDim o)) _ ℂ) a a' *
        (1 : Matrix (Fin (G.C.clifford.rhoDim o)) _ ℂ) b b') * w (y0, a', b')) = w (y0, a, b) := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ => ?_
        simp [Matrix.one_apply, Ne.symm ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hSum] at hEv
    exact hEv.symm
  let eFrob : W ≃ₗ[ℂ] StabFixed :=
    { toFun := fun w => ⟨fun p => w.1 (y0, p.1, p.2), fun s a' b' => by
        let g : G.H_D := G.liftRep o y0 * s.1 * (G.liftRep o y0)⁻¹
        have hLabMem : G.label g ∈ G.C.clifford.stab o := by
          simp only [g, map_mul, map_inv, G.hLiftRepLabel]
          exact (G.C.clifford.stab o).mul_mem
            ((G.C.clifford.stab o).mul_mem hOut1Mem s.2)
            ((G.C.clifford.stab o).inv_mem hOut1Mem)
        have hFix1 : (G.label g)⁻¹ • y0 = y0 := hSmulY0 _ ((G.C.clifford.stab o).inv_mem hLabMem)
        have hFix1' : (G.label g) • y0 = y0 := hSmulY0 _ hLabMem
        have hCocS : gcr_cocycle G o g ((G.label g)⁻¹ • y0) = s := by
          apply Subtype.ext
          rw [hFix1]
          dsimp only [gcr_cocycle]
          rw [hFix1']
          simp [g, mul_assoc]
        have hEv := congrFun (w.2 g) (y0, a', b')
        rw [hApply, hCocS, hFix1] at hEv
        exact hEv⟩
      invFun := fun u => ⟨fun p => u.1 (p.2.1, p.2.2), fun g => by
        funext ⟨y', a', b'⟩
        rw [hApply]
        exact u.2 (gcr_cocycle G o g ((G.label g)⁻¹ • y')) a' b'⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun w => by
        apply Subtype.ext; funext ⟨y, a, b⟩
        exact (hConst w.1 w.2 y a b).symm
      right_inv := fun _ => rfl }
  rw [eFrob.finrank_eq]
  -- Step 2: Evaluate `finrank ℂ StabFixed` from `hTrivType` / `hNonTrivType` + `hLabelSurj`
  split_ifs with hTriv
  · rcases G.hTrivType o hTriv with ⟨hDim1, hNonCM1, hCM1⟩
    let a0 : Fin (G.C.clifford.nonCMDim o) := ⟨0, by omega⟩
    let eTriv : StabFixed ≃ₗ[ℂ] (G.C.clifford.rho o).fixedSubspace :=
      { toFun := fun u => ⟨fun b => u.1 (a0, b), fun k => by
          obtain ⟨h, hh⟩ := G.hLabelSurj k.1
          let s : (G.C.clifford.stab o).comap G.label :=
            ⟨h, Subgroup.mem_comap.mpr (by rw [hh]; exact k.2)⟩
          funext b'
          have hu := u.2 s a0 b'
          have hCMs : gcr_cmMonomial G o s = 1 := hCM1 s
          rw [hCMs, hNonCM1 s] at hu
          have hSubK : gcr_stabLabel G o s = k := Subtype.ext hh
          rw [hSubK] at hu
          have hOnlyA0 : ∀ a : Fin (G.C.clifford.nonCMDim o), a = a0 := fun a =>
            Fin.ext (by omega)
          rw [Finset.sum_eq_single a0] at hu
          · simpa [Matrix.mulVec, dotProduct] using hu
          · intro a _ ha; exact absurd (hOnlyA0 a) ha
          · intro hMem; exact absurd (Finset.mem_univ _) hMem⟩
        invFun := fun v => ⟨fun p => v.1 p.2, fun s a' b' => by
          have hCMs : gcr_cmMonomial G o s = 1 := hCM1 s
          rw [hCMs, hNonCM1 s]
          have hOnlyA0 : ∀ a : Fin (G.C.clifford.nonCMDim o), a = a' := fun a =>
            Fin.ext (by omega)
          rw [Finset.sum_eq_single a']
          · have hv := congrFun (v.2 (gcr_stabLabel G o s)) b'
            simpa [Matrix.mulVec, dotProduct] using hv
          · intro a _ ha; exact absurd (hOnlyA0 a) ha
          · intro hMem; exact absurd (Finset.mem_univ _) hMem⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun u => by
          apply Subtype.ext; funext ⟨a, b⟩
          have ha : a = a0 := Fin.ext (by omega)
          rw [ha]
        right_inv := fun _ => rfl }
    exact eTriv.finrank_eq
  · have hBot : StabFixed = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      funext ⟨a, b⟩
      have hCol : (fun a' => u (a', b)) = 0 := by
        apply G.hNonTrivType o hTriv
        intro s hs1
        funext a'
        have hEv := hu s a' b
        have hRho1 : (G.C.clifford.rho o).ρ (gcr_stabLabel G o s) = 1 := by
          have hEq : gcr_stabLabel G o s = 1 := Subtype.ext hs1
          rw [hEq, map_one]
        rw [hRho1] at hEv
        have hInner : ∀ a₁, (∑ b₁, (gcr_cmMonomial G o s * (G.nonCMRep o).ρ s a' a₁ *
            (1 : Matrix (Fin (G.C.clifford.rhoDim o)) _ ℂ) b b₁) * u (a₁, b₁)) =
            (gcr_cmMonomial G o s * (G.nonCMRep o).ρ s a' a₁) * u (a₁, b) := fun a₁ => by
          rw [Finset.sum_eq_single b]
          · simp
          · intro b₁ _ hb₁; simp [Ne.symm hb₁]
          · intro hMem; exact absurd (Finset.mem_univ _) hMem
        simp only [hInner] at hEv
        simpa [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, gcr_cmMonomial] using hEv
      exact congrFun hCol a
    rw [hBot, finrank_bot]

private lemma unitary_fixedOrth_props {H : Type*} [Group H] {d : ℕ}
    (W : UnitaryMatrixRep H d) :
    IsCompl W.fixedSubspace W.fixedOrthComplement ∧
    (∀ v ∈ W.fixedOrthComplement, (∀ g : H, W.ρ g *ᵥ v = v) → v = 0) ∧
    (∀ g : H,
      LinearMap.trace ℂ W.fixedOrthComplement (W.fixedOrthMap g) =
        Matrix.trace (W.ρ g) - (Module.finrank ℂ W.fixedSubspace : ℂ)) := by
  have hDisjSub : Disjoint W.fixedSubspace W.fixedOrthComplement := by
    rw [Submodule.disjoint_def]
    intro v hvF hvO
    have hZero : dotProduct (star v) v = 0 := hvO v hvF
    have hRe : (dotProduct (star v) v).re = ∑ i : Fin d, ‖v i‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hSum0 : ∑ i : Fin d, ‖v i‖ ^ 2 = 0 := by rw [← hRe, hZero, Complex.zero_re]
    funext i
    have hTerm : ‖v i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hSum0 i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hTerm)
  have hCompl : IsCompl W.fixedSubspace W.fixedOrthComplement := by
    refine ⟨hDisjSub, ?_⟩
    rw [codisjoint_iff]
    let k := Module.finrank ℂ W.fixedSubspace
    let b := Module.finBasis ℂ W.fixedSubspace
    let ψ : (Fin d → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
      { toFun := fun v i => dotProduct (star (b i).1) v
        map_add' := fun u v => by funext i; exact dotProduct_add _ u v
        map_smul' := fun r v => by
          funext i
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hker : LinearMap.ker ψ = W.fixedOrthComplement := by
      ext v
      simp only [LinearMap.mem_ker]
      constructor
      · intro hv u hu
        have hrepr := (b.sum_repr ⟨u, hu⟩).symm
        have hu_eq : u = ∑ i : Fin k, b.repr ⟨u, hu⟩ i • (b i).1 := by
          have h1 := congrArg Subtype.val hrepr
          simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h1
        rw [hu_eq, star_sum, sum_dotProduct]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [star_smul, smul_dotProduct]
        have hvi : dotProduct (star (b i).1) v = 0 := congrFun hv i
        rw [hvi, smul_zero]
      · intro hv
        funext i
        exact hv (b i).1 (b i).2
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hker, Module.finrank_fin_fun ℂ] at hrn
    have hrange_le : Module.finrank ℂ (LinearMap.range ψ) ≤ k :=
      le_trans (Submodule.finrank_le _) (by rw [Module.finrank_fin_fun ℂ])
    have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq W.fixedSubspace W.fixedOrthComplement
    rw [hDisjSub.eq_bot, finrank_bot, add_zero] at hsup_eq
    have htop_le : Module.finrank ℂ ↥(W.fixedSubspace ⊔ W.fixedOrthComplement) ≤ d :=
      le_trans (Submodule.finrank_le _) (by rw [Module.finrank_fin_fun ℂ])
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun ℂ]; omega)
  have hPart4 : ∀ v ∈ W.fixedOrthComplement, (∀ g : H, W.ρ g *ᵥ v = v) → v = 0 :=
    fun v hvO hvF => (Submodule.disjoint_def.mp hDisjSub) v hvF hvO
  have hPart5 : ∀ g : H,
      LinearMap.trace ℂ W.fixedOrthComplement (W.fixedOrthMap g) =
        Matrix.trace (W.ρ g) - (Module.finrank ℂ W.fixedSubspace : ℂ) := by
    intro g
    let e : (W.fixedSubspace × W.fixedOrthComplement) ≃ₗ[ℂ] (Fin d → ℂ) :=
      Submodule.prodEquivOfIsCompl W.fixedSubspace W.fixedOrthComplement hCompl
    have hconj : e.conj (LinearMap.prodMap (LinearMap.id : W.fixedSubspace →ₗ[ℂ] W.fixedSubspace)
        (W.fixedOrthMap g)) = Matrix.toLin' (W.ρ g) := by
      apply LinearMap.ext
      intro w
      obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective w
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.id_apply,
        Matrix.toLin'_apply]
      change u.1 + W.ρ g *ᵥ v.1 = W.ρ g *ᵥ (u.1 + v.1)
      rw [Matrix.mulVec_add, u.2 g]
    have htr : Matrix.trace (W.ρ g) =
        (Module.finrank ℂ W.fixedSubspace : ℂ) +
        LinearMap.trace ℂ W.fixedOrthComplement (W.fixedOrthMap g) := by
      rw [← Matrix.trace_toLin'_eq, ← hconj, LinearMap.trace_conj', LinearMap.trace_prodMap',
        LinearMap.trace_id]
    exact eq_sub_of_add_eq' htr.symm
  exact ⟨hCompl, hPart4, hPart5⟩

theorem theorem_3_4_global_clifford_representation_application_proof
    (G : GlobalCliffordRepContext) :
    ∃ (d : ℕ) (P_H : UnitaryMatrixRep G.H_D d),
      (∀ (v : G.C.complementField.Place) (j : ℕ), 1 ≤ j →
        Matrix.trace (P_H.ρ ((G.retH v) ^ j)) = G.C.clifford.traceH v j ∧
        G.C.clifford.traceH v j = G.C.clifford.traceK v j ∧
        G.C.clifford.traceK v j =
          LinearMap.trace ℂ G.C.M_space (G.C.actM (G.C.frobElemM v ^ j))) ∧
      (∀ (v : G.C.complementField.Place) (h₀ : G.H_D) (j : ℕ), 1 ≤ j →
        Matrix.trace (P_H.ρ (G.retHConj v h₀ ^ j)) =
          Matrix.trace (P_H.ρ ((G.retH v) ^ j))) ∧
      Module.finrank ℂ P_H.fixedSubspace = G.C.clifford.invDimH ∧
      G.C.clifford.invDimH = expectedInvDim G.C.parity.w G.C.parity.evenInvDim ∧
      IsCompl P_H.fixedSubspace P_H.fixedOrthComplement ∧
      (∀ w ∈ P_H.fixedOrthComplement, (∀ g : G.H_D, P_H.ρ g *ᵥ w = w) → w = 0) ∧
      (∀ (v : G.C.complementField.Place) (j : ℕ), 1 ≤ j →
        LinearMap.trace ℂ P_H.fixedOrthComplement (P_H.fixedOrthMap ((G.retH v) ^ j)) =
          G.C.complementField.bD v j) := by
  classical
  let : ∀ o : Fin G.C.clifford.numOrbits,
      Fintype (G.C.clifford.signTorus.GD ⧸ G.C.clifford.stab o) := fun _ => Fintype.ofFinite _
  let Idx := Σ o : Fin G.C.clifford.numOrbits, gcr_OrbitIdx G o
  let d : ℕ := Fintype.card Idx
  let e : Idx ≃ Fin d := Fintype.equivFin Idx
  let rawMat : G.H_D → Matrix Idx Idx ℂ :=
    fun g => Matrix.blockDiagonal' (fun o => gcr_orbitMat G o g)
  let P_H : UnitaryMatrixRep G.H_D d :=
    { ρ :=
        { toFun := fun g => Matrix.reindex e e (rawMat g)
          map_one' := by
            have h1 : rawMat 1 = 1 := by
              ext ⟨o₁, idx₁⟩ ⟨o₂, idx₂⟩
              by_cases ho : o₁ = o₂
              · subst ho
                simp [rawMat, Matrix.blockDiagonal'_apply, gcr_orbitMat_one, Matrix.one_apply]
              · simp [rawMat, Matrix.blockDiagonal'_apply, ho]
            ext i j
            rw [h1]
            simp [Matrix.reindex_apply, Matrix.one_apply]
          map_mul' := fun g₁ g₂ => by
            have hm : rawMat (g₁ * g₂) = rawMat g₁ * rawMat g₂ := by
              have hEq : (fun o => gcr_orbitMat G o (g₁ * g₂)) =
                  (fun o => gcr_orbitMat G o g₁ * gcr_orbitMat G o g₂) :=
                funext fun o => gcr_orbitMat_mul G o g₁ g₂
              simpa only [rawMat, hEq] using
                (Matrix.blockDiagonal'_mul (fun o => gcr_orbitMat G o g₁)
                  (fun o => gcr_orbitMat G o g₂))
            rw [hm]
            simp [Matrix.reindex_apply] }
      hUnitary := fun g => by
        change Matrix.reindex e e (rawMat g) * (Matrix.reindex e e (rawMat g))ᴴ = 1
        have hH : (Matrix.reindex e e (rawMat g))ᴴ = Matrix.reindex e e (rawMat g)ᴴ := by
          ext i j; rfl
        have hMul : Matrix.reindex e e (rawMat g) * Matrix.reindex e e (rawMat g)ᴴ =
            Matrix.reindex e e (rawMat g * (rawMat g)ᴴ) := by
          simp [Matrix.reindex_apply]
        have hu : rawMat g * (rawMat g)ᴴ = 1 := by
          have hConj : (rawMat g)ᴴ = Matrix.blockDiagonal' (fun o => (gcr_orbitMat G o g)ᴴ) :=
            Matrix.blockDiagonal'_conjTranspose _
          rw [hConj]
          have hProd : rawMat g * Matrix.blockDiagonal' (fun o => (gcr_orbitMat G o g)ᴴ) =
              Matrix.blockDiagonal' (fun o => gcr_orbitMat G o g * (gcr_orbitMat G o g)ᴴ) :=
            (Matrix.blockDiagonal'_mul _ _).symm
          rw [hProd]
          ext ⟨o₁, idx₁⟩ ⟨o₂, idx₂⟩
          by_cases ho : o₁ = o₂
          · subst ho
            simp [Matrix.blockDiagonal'_apply, gcr_orbitMat_unitary, Matrix.one_apply]
          · simp [Matrix.blockDiagonal'_apply, ho]
        rw [hH, hMul, hu]
        ext i j; simp [Matrix.reindex_apply, Matrix.one_apply] }
  -- 1. Global trace match at every positive return power `(G.retH v) ^ j`
  have hClifford := clifford_orbit_power_trace_match_proof G.C.clifford
  have hTraceMatch : ∀ (v : G.C.complementField.Place) (j : ℕ), 1 ≤ j →
      Matrix.trace (P_H.ρ ((G.retH v) ^ j)) = G.C.clifford.traceH v j ∧
      G.C.clifford.traceH v j = G.C.clifford.traceK v j ∧
      G.C.clifford.traceK v j =
        LinearMap.trace ℂ G.C.M_space (G.C.actM (G.C.frobElemM v ^ j)) := by
    intro v j hj
    have hPH : Matrix.trace (P_H.ρ ((G.retH v) ^ j)) = G.C.clifford.traceH v j := by
      change Matrix.trace (Matrix.reindex e e (rawMat ((G.retH v) ^ j))) = G.C.clifford.traceH v j
      have hTrRe : Matrix.trace (Matrix.reindex e e (rawMat ((G.retH v) ^ j))) =
          Matrix.trace (rawMat ((G.retH v) ^ j)) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact e.symm.sum_comp (fun p => rawMat ((G.retH v) ^ j) p p)
      have hTrBlk : Matrix.trace (rawMat ((G.retH v) ^ j)) =
          ∑ o : Fin G.C.clifford.numOrbits, Matrix.trace (gcr_orbitMat G o ((G.retH v) ^ j)) := by
        simp only [Matrix.trace, Matrix.diag, rawMat]
        rw [Fintype.sum_sigma]
        simp only [Matrix.blockDiagonal'_apply_eq]
      rw [hTrRe, hTrBlk]
      unfold CliffordOrbitContext.traceH
      refine Finset.sum_congr rfl fun o _ => ?_
      convert gcr_orbitMat_trace_ret G o v j hj
    refine ⟨hPH, hClifford.1 v j hj, (G.C.hLocalTraceMatch v j hj).symm⟩
  -- 2. Conjugacy invariance at actual returns `returnElem (tx * h₀) (h_p (ratPrime v)) (resDeg v)`
  have hConjInv : ∀ (v : G.C.complementField.Place) (h₀ : G.H_D) (j : ℕ), 1 ≤ j →
      Matrix.trace (P_H.ρ (G.retHConj v h₀ ^ j)) = Matrix.trace (P_H.ρ ((G.retH v) ^ j)) := by
    intro v h₀ j _
    have hEq : G.retHConj v h₀ = h₀⁻¹ * G.retH v * h₀ := by
      apply Subtype.ext
      change returnElem (G.tx v * h₀.1) (G.h_p (G.C.complementField.ratPrime v))
          (G.C.complementField.resDeg v) =
        h₀.1⁻¹ * returnElem (G.tx v) (G.h_p (G.C.complementField.ratPrime v))
          (G.C.complementField.resDeg v) * h₀.1
      simp only [returnElem, mul_inv_rev, mul_assoc]
    have hPow : ∀ k : ℕ, G.retHConj v h₀ ^ k = h₀⁻¹ * (G.retH v) ^ k * h₀ := fun k => by
      rw [hEq]
      induction k with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, pow_succ]; simp [mul_assoc]
    rw [hPow j, map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, ← map_mul]
    simp
  -- 3. Fixed-subspace dimension = `G.C.clifford.invDimH = expectedInvDim`
  let OrbFixed (o : Fin G.C.clifford.numOrbits) : Submodule ℂ (gcr_OrbitIdx G o → ℂ) :=
    { carrier := {w | ∀ g : G.H_D, gcr_orbitMat G o g *ᵥ w = w}
      add_mem' := fun ha hb g => by rw [Matrix.mulVec_add, ha g, hb g]
      zero_mem' := fun g => Matrix.mulVec_zero _
      smul_mem' := fun r _ ha g => by rw [Matrix.mulVec_smul, ha g] }
  let eFixed : P_H.fixedSubspace ≃ₗ[ℂ] (∀ o : Fin G.C.clifford.numOrbits, OrbFixed o) :=
    { toFun := fun w o => ⟨fun idx => w.1 (e ⟨o, idx⟩), fun g => by
        funext idx
        have hW := congrFun (w.2 g) (e ⟨o, idx⟩)
        change (Matrix.reindex e e (rawMat g) *ᵥ w.1) (e ⟨o, idx⟩) = w.1 (e ⟨o, idx⟩) at hW
        have hLHS : (Matrix.reindex e e (rawMat g) *ᵥ w.1) (e ⟨o, idx⟩) =
            (gcr_orbitMat G o g *ᵥ (fun idx' => w.1 (e ⟨o, idx'⟩))) idx := by
          simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply]
          rw [← e.sum_comp]
          simp only [Equiv.symm_apply_apply, rawMat, Matrix.blockDiagonal'_apply]
          rw [Fintype.sum_sigma]
          rw [Finset.sum_eq_single o]
          · simp
          · intro o' _ ho'
            refine Finset.sum_eq_zero fun idx' _ => ?_
            simp [Ne.symm ho']
          · intro hMem; exact absurd (Finset.mem_univ _) hMem
        rwa [← hLHS]⟩
      invFun := fun f => ⟨fun i => (f (e.symm i).1).1 (e.symm i).2, fun g => by
        funext i
        rcases hEqP : e.symm i with ⟨o0, idx0⟩
        simp only [P_H, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          MonoidHom.coe_mk, OneHom.coe_mk, hEqP]
        rw [← e.sum_comp]
        simp only [Equiv.symm_apply_apply, rawMat, Matrix.blockDiagonal'_apply]
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single o0]
        · have hSimp : ∀ x : gcr_OrbitIdx G o0,
              (f (e.symm (e ⟨o0, x⟩)).1).1 (e.symm (e ⟨o0, x⟩)).2 = (f o0).1 x := fun x => by
            have h := e.symm_apply_apply ⟨o0, x⟩
            generalize e.symm (e ⟨o0, x⟩) = q at h ⊢
            cases h; rfl
          have hf := congrFun ((f o0).2 g) idx0
          simp only [hSimp]
          simpa [Matrix.mulVec, dotProduct] using hf
        · intro o' _ ho'
          refine Finset.sum_eq_zero fun idx' _ => ?_
          simp [Ne.symm ho']
        · intro hMem; exact absurd (Finset.mem_univ _) hMem⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun w => by
        apply Subtype.ext; funext i
        simp
      right_inv := fun f => by
        funext o; apply Subtype.ext; funext idx
        change (f (e.symm (e ⟨o, idx⟩)).1).1 (e.symm (e ⟨o, idx⟩)).2 = (f o).1 idx
        have h := e.symm_apply_apply ⟨o, idx⟩
        generalize e.symm (e ⟨o, idx⟩) = q at h ⊢
        cases h; rfl }
  have hFixDim : Module.finrank ℂ P_H.fixedSubspace = G.C.clifford.invDimH := by
    rw [eFixed.finrank_eq, Module.finrank_pi_fintype]
    unfold CliffordOrbitContext.invDimH
    refine Finset.sum_congr rfl fun o _ => gcr_orbitFixed_finrank G o
  have hInvDimExp : G.C.clifford.invDimH = expectedInvDim G.C.parity.w G.C.parity.evenInvDim := by
    rw [hClifford.2.2.2.2, G.C.hInvDimMatch]
  -- 4. Orthogonal complement and trace subtraction = `C.complementField.bD v j`
  rcases unitary_fixedOrth_props P_H with ⟨hCompl, hNoFix, hOrthTr⟩
  have hCompBD : ∀ (v : G.C.complementField.Place) (j : ℕ), 1 ≤ j →
      LinearMap.trace ℂ P_H.fixedOrthComplement (P_H.fixedOrthMap ((G.retH v) ^ j)) =
        G.C.complementField.bD v j := by
    intro v j hj
    rw [hOrthTr ((G.retH v) ^ j), (hTraceMatch v j hj).1, hFixDim, G.C.hComplementTrace v j hj]
  exact ⟨d, P_H, hTraceMatch, hConjInv, hFixDim, hInvDimExp, hCompl, hNoFix, hCompBD⟩

end RMSatoTate.Proofs
